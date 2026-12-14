import Submission.Selector.SolveCutoff

set_option autoImplicit false

/-! # The solved weight: explicit entries, valid divisions, operation count

Facts about `cutWeight` used by its machine implementation:

* `kraw_coeff_eq`, `typeEntry_eq`: the system entries as word arithmetic,
  `[z^u](1−z)^h(1+z)^{n−h} = pos − neg` with `pos`/`neg` the even/odd halves of
  `∑_a (−1)^a C(h,a) C(n−h,u−a)` (`krawPos`, `krawNeg`).
* `cut_rowsIndep`, `cut_pivot_pos`, `cut_pivot_complex_ne_zero`: under the hypotheses of
  `selector_mask_at_cutoff`, every pivot of the Gram elimination is a positive rational, so its
  image in the complex scalar registers is nonzero (every `inv` of the RAM run is valid).
* `weightOps`, `weightOps_le`, `cutWeight_ops_le`: the operation count of the explicit
  pipeline is `≤ 8·d·(n+1)^(3d+2)` for `n, d ≥ 1`.

The count is structural: `weightOps` adds, stage by stage, the number of arithmetic operations
the definitions `krawPos`/`krawNeg`, `sysM`, `sysRhs`, `gram`, `solve`, `gramSolve` and
`solvedWeight` perform on tables of the given sizes (see each summand). It is a separate result
from the machine realization (`Cube/WeightElimRAM.lean`, `Cube/WeightStageRAM.lean`,
`Cube/PlanStageWeightSel.lean`), whose cost is bounded by a polynomial in the size, not by
`weightOps`.
-/

namespace Selector

open Polynomial Finset

theorem coeff_one_sub_X_pow (h a : ℕ) :
    ((1 - X : ℤ[X]) ^ h).coeff a = (-1) ^ a * (h.choose a : ℤ) := by
  have hterm : ∀ m, (-X : ℤ[X]) ^ m * 1 ^ (h - m) * (h.choose m : ℤ[X]) =
      C ((-1) ^ m * (h.choose m : ℤ)) * X ^ m := by
    intro m
    rw [neg_pow, one_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [show (1 - X : ℤ[X]) = -X + 1 by ring, add_pow, finsetSum_coeff]
  simp_rw [hterm, coeff_C_mul_X_pow]
  rw [sum_eq_single a]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · intro ha
    have : h < a := by simp at ha; omega
    simp [Nat.choose_eq_zero_of_lt this]

/-- The even half of the Krawtchouk convolution (a word). -/
def krawPos (n h u : ℕ) : ℕ :=
  ∑ a ∈ range (u + 1), if a % 2 = 0 then h.choose a * (n - h).choose (u - a) else 0

/-- The odd half of the Krawtchouk convolution (a word). -/
def krawNeg (n h u : ℕ) : ℕ :=
  ∑ a ∈ range (u + 1), if a % 2 = 1 then h.choose a * (n - h).choose (u - a) else 0

/-- **Krawtchouk coefficients in words**: `[z^u](1−z)^h(1+z)^{n−h} = krawPos − krawNeg`. -/
theorem kraw_coeff_eq (n h u : ℕ) :
    (kraw n h).coeff u = (krawPos n h u : ℤ) - krawNeg n h u := by
  rw [kraw, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, krawPos, krawNeg]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_one_sub_X_pow, coeff_one_add_X_pow]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · simp only [ha, ite_true, show ¬ (0 = 1) from by omega, ite_false,
      (Nat.even_iff.mpr ha).neg_one_pow]
    ring
  · simp only [ha, ite_true, show ¬ (1 = 0) from by omega, ite_false,
      (Nat.odd_iff.mpr ha).neg_one_pow]
    ring

/-- The system entries in words. -/
theorem typeEntry_eq {d : ℕ} (n : ℕ) (h u : Fin d → ℕ) :
    typeEntry n h u = ∏ i, ((krawPos n (h i) (u i) : ℤ) - krawNeg n (h i) (u i)) := by
  unfold typeEntry
  exact prod_congr rfl fun i _ => kraw_coeff_eq n (h i) (u i)

end Selector

namespace Selector.Solve

open Finset Selector

variable {d : ℕ}

/-! ### Valid divisions -/

/-- The Gram table of the `cutWeight` system. -/
noncomputable def cutGram (θn θd j : ℕ) (w : Fin d → ℝ) (β : ℝ) : ℕ → ℕ → ℚ :=
  gram (bandCols (2 ^ j - 1) w β).length
    (sysM (2 ^ j - 1) (massOrd (2 ^ j - 1)) (cutRows θn θd (2 ^ j - 1)) (bandCols (2 ^ j - 1) w β))

/-- Under the hypotheses of `selector_mask_at_cutoff` (cutoff `θn/θd`), the list system of
`cutWeight` has independent rows. -/
theorem cut_rowsIndep {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (θn θd : ℕ)
    (hθd : 0 < θd)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β) :
    RowsIndep (cutRows (d := d) θn θd (2 ^ j - 1)).length (bandCols (2 ^ j - 1) w β).length
      (sysM (2 ^ j - 1) (massOrd (2 ^ j - 1)) (cutRows θn θd (2 ^ j - 1))
        (bandCols (2 ^ j - 1) w β)) := by
  classical
  set n := 2 ^ j - 1 with hndef
  have hn : 1 ≤ n := by
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  set c : ℝ := (θn : ℝ) / θd with hcdef
  set I := (box d n).filter fun k => ∑ i, orderEntropy n (k i) ≤ c * d * Real.log 2 with hI
  have hIbox : ∀ k ∈ I, ∀ i, k i ≤ n := fun k hk => mem_box.mp (mem_filter.mp hk).1
  have hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I := by
    intro k hk k' hk'
    obtain ⟨hkb, hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_box.mpr fun i => (hk' i).trans (mem_box.mp hkb i), ?_⟩
    refine le_trans (sum_le_sum fun i _ => ?_) hke
    exact orderEntropy_mono hn (hk' i) (mem_box.mp hkb i)
  have hIl : ∀ k, k ∈ cutRows θn θd n ↔ k ∈ I := by
    intro k
    rw [mem_cutRows_iff hθd hn, hI, mem_filter, mem_box]
  have hcube : ∀ k ∈ I, CubeHyp (↑(weightedBand d n w β) : Set (Fin d → ℕ))
      (fun i => if h : i.val < d' then layer ⟨i.val, h⟩ else 0)
      (Finsupp.equivFunOnFinite.symm k) := fun k hk =>
    (roundingStatement d d' n hd layer t w k E W η maxLen (hIbox k hk) hW hw1 hη
      (halloc k (hIbox k hk) (mem_filter.mp hk).2)).elim fun A =>
        cube_of_intAllocation _ _ w k _ β A hβ
  exact rowsIndep_of_li n (massOrd n) I (weightedBand d n w β) _ _ (cutRows_nodup θn θd n) hIl
    (fun u => mem_bandCols)
    (typeRows_linearIndependent j (massOrd n) (massStart n)
      (fun k hk => massStart_add_le hn k hk) (fun k _ h h1 h2 => massOrd_prefix k h h1 h2) I
      (weightedBand d n w β) _ hIlow hIbox (fun _ hu => (mem_weightedBand.mp hu).1) hcube)

/-- **Every pivot of the `cutWeight` elimination is a positive rational.** -/
theorem cut_pivot_pos {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (θn θd : ℕ)
    (hθd : 0 < θd)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β) :
    ∀ k < (cutRows (d := d) θn θd (2 ^ j - 1)).length,
      0 < pivot (cutGram θn θd j w β) k :=
  (gram_PD (cut_rowsIndep hd j hj θn θd hθd layer t w E W η β maxLen hW hw1 hη halloc
    hβ)).pivot_pos

/-- **Valid complex divisions**: the elimination run on the complex images of the Gram
entries has every pivot nonzero (it is the image of a positive rational, `pivot_map`). -/
theorem cut_pivot_complex_ne_zero {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (θn θd : ℕ)
    (hθd : 0 < θd)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β) :
    ∀ k < (cutRows (d := d) θn θd (2 ^ j - 1)).length,
      pivot (fun r s => ((cutGram θn θd j w β r s : ℚ) : ℂ)) k ≠ 0 := by
  intro k hk
  have h := cut_pivot_pos hd j hj θn θd hθd layer t w E W η β maxLen hW hw1 hη halloc hβ k hk
  have e := pivot_map (Rat.castHom ℂ) k (cutGram θn θd j w β)
  simp only [Rat.coe_castHom] at e
  rw [e]
  exact_mod_cast h.ne'

/-! ### Operation count -/

theorem length_boxList : ∀ (d n : ℕ), (boxList d n).length = (n + 1) ^ d
  | 0, _ => rfl
  | d + 1, n => by
    rw [boxList, List.length_flatMap]
    simp only [List.length_map, length_boxList d n, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul]
    ring

theorem length_cutRows_le (θn θd n : ℕ) : (cutRows (d := d) θn θd n).length ≤ (n + 1) ^ d :=
  (List.length_filter_le _ _).trans (length_boxList d n).le

theorem length_bandCols_le (n : ℕ) (w : Fin d → ℝ) (β : ℝ) :
    (bandCols n w β).length ≤ (n + 1) ^ d := by
  classical
  unfold bandCols
  exact (List.length_filter_le _ _).trans (length_boxList d n).le

/-- Arithmetic operations of the explicit pipeline, `a` rows, `b` columns, box `[0,n]^d`:
* Krawtchouk table, `(n+1)²` entries `(h,u)`: binomials by Pascal and the two halves
  (`≤ 2(u+1)` mul/add each) and one subtraction: `≤ 4(n+1)³`;
* system entries `sysM`: `a·b` products of `d` table values: `a·b·d`;
* right side `sysRhs`: `a` sums over the box of `x₀(u)·entry` (`d + 2` each), one negation:
  `a·((n+1)^d (d+2) + 1)`;
* Gram table, elimination, `Mᵀ y`: `gramOps a b`;
* `solvedWeight` on the box (sub, div by 2, add, and a lookup): `4(n+1)^d`. -/
def weightOps (n d a b : ℕ) : ℕ :=
  4 * (n + 1) ^ 3 + a * b * d + a * ((n + 1) ^ d * (d + 2) + 1) + gramOps a b + 4 * (n + 1) ^ d

private theorem poly_bound (q N d : ℕ) (hq : 2 ≤ q) (hN : q ≤ N) (hd : 1 ≤ d) :
    4 * q ^ 3 + N * N * d + N * (N * (d + 2) + 1) + 2 * N * N * N + 2 * (N + 1) ^ 3 +
      2 * N * N + 4 * N ≤ 8 * d * (q ^ 2 * N ^ 3) := by
  have hN2 : 2 ≤ N := le_trans hq hN
  have A : 2 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ hN2
  have B : d * (2 * (N * N)) ≤ d * (N * (N * N)) := Nat.mul_le_mul_left _ A
  have C : 2 * N ≤ N * N := Nat.mul_le_mul_right _ hN2
  have S : N * N * d + N * (N * (d + 2) + 1) + 2 * N * N * N + 2 * (N + 1) ^ 3 + 2 * N * N +
      4 * N ≤ (d + 13) * (N * (N * N)) := by
    ring_nf; ring_nf at A B C; omega
  have hq3 : q * q * q ≤ q * q * N := Nat.mul_le_mul_left _ hN
  have h4 : 4 ≤ N * N := by nlinarith
  have hqq : 4 ≤ q * q := by nlinarith
  have D : q * q * N * 4 ≤ q * q * N * (N * N) := Nat.mul_le_mul_left _ h4
  set X := N * (N * N) with hX
  have E : X * 4 ≤ X * (q * q) := Nat.mul_le_mul_left _ hqq
  have F : d * (X * 4) ≤ d * (X * (q * q)) := Nat.mul_le_mul_left _ E
  have G : X * (q * q) ≤ d * (X * (q * q)) := Nat.le_mul_of_pos_left _ hd
  have hN3 : N ^ 3 = X := by rw [hX]; ring
  rw [hN3]
  have : 4 * q ^ 3 ≤ q ^ 2 * X := by
    have : q ^ 2 * X = q * q * N * (N * N) := by rw [hX]; ring
    rw [this]; nlinarith
  have H : (d + 13) * X ≤ 7 * d * (q ^ 2 * X) := by
    have : q ^ 2 * X = X * (q * q) := by ring
    rw [this]; nlinarith
  nlinarith

/-- **Operation count**: with at most `(n+1)^d` rows and columns, `n ≥ 1`, `d ≥ 1`, the
pipeline uses `≤ 8·d·(n+1)^(3d+2)` arithmetic operations. -/
theorem weightOps_le (n d a b : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (ha : a ≤ (n + 1) ^ d)
    (hb : b ≤ (n + 1) ^ d) : weightOps n d a b ≤ 8 * d * (n + 1) ^ (3 * d + 2) := by
  unfold weightOps gramOps
  set N := (n + 1) ^ d with hNdef
  have hqN : n + 1 ≤ N := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ N := Nat.pow_le_pow_right (by omega) hd
  have hpow : (n + 1) ^ (3 * d + 2) = (n + 1) ^ 2 * N ^ 3 := by
    rw [hNdef, ← pow_mul, ← pow_add]; ring_nf
  rw [hpow]
  have hel := elimOps_le a
  have h1 : a * b * d ≤ N * N * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
  have h2 : a * (N * (d + 2) + 1) ≤ N * (N * (d + 2) + 1) := Nat.mul_le_mul_right _ ha
  have h3 : 2 * a * a * b ≤ 2 * N * N * N :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) ha) hb
  have h4 : 2 * (a + 1) ^ 3 ≤ 2 * (N + 1) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have h5 : 2 * a * b ≤ 2 * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
  have := poly_bound (n + 1) N d (by omega) hqN hd
  omega

/-- **The cost of `cutWeight`**: `≤ 8·d·(n+1)^(3d+2)` operations, `n = 2^j − 1`. -/
theorem cutWeight_ops_le (θn θd j : ℕ) (hj : 1 ≤ j) (hd : 1 ≤ d) (w : Fin d → ℝ) (β : ℝ) :
    weightOps (2 ^ j - 1) d (cutRows (d := d) θn θd (2 ^ j - 1)).length
      (bandCols (2 ^ j - 1) w β).length ≤ 8 * d * (2 ^ j - 1 + 1) ^ (3 * d + 2) := by
  have hn : 1 ≤ 2 ^ j - 1 := by
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact weightOps_le _ d _ _ hn hd (length_cutRows_le θn θd _) (length_bandCols_le _ w β)

end Selector.Solve
