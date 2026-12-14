import Submission.Selector.Allocation
import Submission.Selector.Mask

/-!
# Realizing the difference cube inside the band

interpolation.md, last paragraph of "A certificate for each extreme coefficient": an integral
allocation (`IntAllocation`) yields a difference cube (`CubeHyp`) inside the weighted band
`|∑_i w_i (u_i - n/2)| ≤ β` as soon as `budget/2 + ∑_i |w_i| / 2 ≤ β`. The site ranks are the
layers.
-/

namespace Selector

open Finset

variable {d : ℕ}

/-- The symmetric weighted band `{u ∈ [0,n]^d : |∑_i w_i (u_i - n/2)| ≤ β}`. -/
noncomputable def weightedBand (d n : ℕ) (w : Fin d → ℝ) (β : ℝ) : Finset (Fin d → ℕ) := by
  classical
  exact (box d n).filter fun u => |∑ i, w i * ((u i : ℝ) - n / 2)| ≤ β

theorem mem_weightedBand {n : ℕ} {w : Fin d → ℝ} {β : ℝ} {u : Fin d → ℕ} :
    u ∈ weightedBand d n w β ↔ (∀ i, u i ≤ n) ∧ |∑ i, w i * ((u i : ℝ) - n / 2)| ≤ β := by
  classical
  unfold weightedBand
  rw [mem_filter, mem_box]

theorem weightedBand_symm {n : ℕ} {w : Fin d → ℝ} {β : ℝ} (u : Fin d → ℕ)
    (hu : u ∈ weightedBand d n w β) : compl n u ∈ weightedBand d n w β := by
  rw [mem_weightedBand] at hu ⊢
  refine ⟨fun i => Nat.sub_le _ _, ?_⟩
  have : ∑ i, w i * (((compl n u) i : ℕ) - (n : ℝ) / 2) = -∑ i, w i * ((u i : ℝ) - n / 2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [compl]
    rw [Nat.cast_sub (hu.1 i)]
    ring
  rw [this, abs_neg]
  exact hu.2

/-! ### List lemmas -/

/-- The coefficient of `e_i` in `∑_{τ ∈ ℓ} (± m_τ) e_{site τ}`. -/
def listCoord (ℓ : SignedList d) (i : Fin d) : ℤ :=
  (ℓ.map fun τ => if τ.site = i then τ.coeff else 0).sum

theorem Term.abs_coeff (τ : Term d) : |τ.coeff| = (τ.mult : ℤ) := by
  unfold Term.coeff Term.mult
  split_ifs <;> simp

theorem listCoord_inner (w : Fin d → ℝ) (ℓ : SignedList d) :
    ∑ i, w i * (listCoord ℓ i : ℝ) = ℓ.value w := by
  classical
  induction ℓ with
  | nil => simp [listCoord, SignedList.value]
  | cons τ ℓ ih =>
    unfold listCoord at ih ⊢
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, sum_add_distrib, ih]
    unfold SignedList.value
    simp only [List.map_cons, List.sum_cons]
    congr 1
    simp only [apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_zero, mul_ite, mul_zero]
    rw [sum_ite_eq]
    simp [mul_comm]

theorem abs_listCoord_le (ℓ : SignedList d) (i : Fin d) : |listCoord ℓ i| ≤ (ℓ.use i : ℤ) := by
  induction ℓ with
  | nil => simp [listCoord, SignedList.use]
  | cons τ ℓ ih =>
    unfold listCoord SignedList.use at *
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · rw [Term.abs_coeff]
    · simp

theorem even_listCoord (ℓ : SignedList d) (i : Fin d)
    (h : ∀ τ ∈ ℓ, τ.site = i → τ.double = true) : Even (listCoord ℓ i) := by
  induction ℓ with
  | nil => simp [listCoord]
  | cons τ ℓ ih =>
    unfold listCoord at *
    simp only [List.map_cons, List.sum_cons]
    refine Even.add ?_ (ih fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
    split_ifs with hs
    · have hd := h τ List.mem_cons_self hs
      unfold Term.coeff Term.mult
      simp only [hd, ite_true]
      split_ifs <;> decide
    · exact ⟨0, rfl⟩

theorem stepVec_eq (i : Fin d) (ℓ : SignedList d) (j : Fin d) :
    stepVec i ℓ j = (if j = i then 1 else 0) - listCoord ℓ j := rfl

/-! ### From the integral allocation to the cube -/

theorem natAbs_eq_toNat_add (z : ℤ) : z.natAbs = z.toNat + (-z).toNat := by omega

/-- **The cube inside the band.** -/
theorem cube_of_intAllocation (n : ℕ) (layer : Fin d → ℕ) (w : Fin d → ℝ) (k : Fin d → ℕ)
    (budget β : ℝ) (A : IntAllocation d n layer w k budget)
    (hβ : budget / 2 + (∑ i, |w i|) / 2 ≤ β) :
    CubeHyp (↑(weightedBand d n w β) : Set (Fin d → ℕ)) layer
      (Finsupp.equivFunOnFinite.symm k) := by
  classical
  set M := A.M
  set p := A.primary
  set v : Fin M → Fin d → ℤ := fun s => stepVec (p s) (A.list s) with hv
  set vp : Fin M → Fin d → ℕ := fun s i => (v s i).toNat with hvp
  set vm : Fin M → Fin d → ℕ := fun s i => (-v s i).toNat with hvm
  have hvpm : ∀ s i, (vp s i + vm s i : ℕ) = (v s i).natAbs := fun s i => by
    simp only [hvp, hvm]; omega
  have hvdiff : ∀ s i, ((vp s i : ℤ) - vm s i) = v s i := fun s i => by
    simp only [hvp, hvm]; omega
  -- coordinate use
  have huse : ∀ i, ∑ s, (v s i).natAbs ≤ n := by
    intro i
    have hcap := A.capacity i
    have h1 : ∀ s, |v s i| ≤ (if p s = i then 1 else 0) + (A.list s).use i := by
      intro s
      simp only [hv, stepVec_eq]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_listCoord_le _ _))
      split_ifs with h1 h2 h2 <;> simp; exact h2 h1.symm
    have h2 : ∑ s, |v s i| ≤ k i + ∑ s, ((A.list s).use i : ℤ) := by
      refine (sum_le_sum fun s _ => h1 s).trans ?_
      rw [sum_add_distrib]
      refine add_le_add (le_of_eq ?_) le_rfl
      rw [← A.count i, sum_boole]
    have h3 : ((∑ s, (v s i).natAbs : ℕ) : ℤ) ≤ (n : ℤ) := by
      push_cast
      exact h2.trans (by exact_mod_cast hcap)
    exact_mod_cast h3
  set AB : Fin d → ℕ := fun i => ∑ s, (vp s i + vm s i) with hAB
  have hABle : ∀ i, AB i ≤ n := fun i => by
    simp only [hAB, hvpm]; exact huse i
  set b : Fin d → ℕ := fun i => (n - AB i) / 2 with hb
  refine ⟨M, p, b, vp, vm, ?_, ?_, ?_, ?_⟩
  · intro i
    exact A.count i
  · intro s
    rw [hvpm, Int.natAbs_odd]
    simp only [hv, stepVec_eq, ite_true]
    have : Even (listCoord (A.list s) (p s)) := even_listCoord _ _ fun τ hτ hsite => by
      rcases A.allowed s τ hτ with hd | hl
      · exact hd
      · rw [hsite] at hl; exact absurd hl (lt_irrefl _)
    obtain ⟨c, hc⟩ := this
    exact ⟨-c, by omega⟩
  · intro s j hj hr
    rw [hvpm, Int.natAbs_even]
    simp only [hv, stepVec_eq, hj, ite_false, zero_sub, even_neg]
    exact even_listCoord _ _ fun τ hτ hsite => by
      rcases A.allowed s τ hτ with hd | hl
      · exact hd
      · rw [hsite] at hl; exact absurd (hl.trans_le hr) (lt_irrefl _)
  · intro T
    rw [Finset.mem_coe, mem_weightedBand]
    have hpt : ∀ i, (b + ∑ s ∈ T, vp s + ∑ s ∈ univ \ T, vm s) i =
        b i + ∑ s ∈ T, vp s i + ∑ s ∈ univ \ T, vm s i := fun i => by
      simp [Finset.sum_apply]
    have hsplit : ∀ i, AB i = ∑ s ∈ T, (vp s i + vm s i) + ∑ s ∈ univ \ T, (vp s i + vm s i) :=
      fun i => by
        rw [hAB, add_comm, sum_sdiff (subset_univ T)]
    refine ⟨fun i => ?_, ?_⟩
    · rw [hpt]
      have h1 : ∑ s ∈ T, vp s i ≤ ∑ s ∈ T, (vp s i + vm s i) :=
        sum_le_sum fun _ _ => Nat.le_add_right _ _
      have h2 : ∑ s ∈ univ \ T, vm s i ≤ ∑ s ∈ univ \ T, (vp s i + vm s i) :=
        sum_le_sum fun _ _ => Nat.le_add_left _ _
      have := hsplit i
      have := hABle i
      have : b i ≤ n - AB i := Nat.div_le_self _ _
      omega
    · -- the weighted deviation
      set ρ : Fin d → ℝ := fun i => (b i : ℝ) - ((n : ℝ) - AB i) / 2 with hρ
      have hρabs : ∀ i, |ρ i| ≤ 1 / 2 := by
        intro i
        have hdm := Nat.div_add_mod (n - AB i) 2
        have hmod := Nat.mod_lt (n - AB i) (by norm_num : 2 > 0)
        have hcast : ((n - AB i : ℕ) : ℝ) = n - AB i := Nat.cast_sub (hABle i)
        have e : (2 * b i + (n - AB i) % 2 : ℕ) = n - AB i := by simp only [hb]; omega
        have e' : (2 * (b i : ℝ) + (((n - AB i) % 2 : ℕ) : ℝ)) = ((n - AB i : ℕ) : ℝ) := by
          exact_mod_cast e
        rw [hcast] at e'
        have : (((n - AB i) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hmod
        have : (0 : ℝ) ≤ (((n - AB i) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; simp only [hρ]; constructor <;> linarith
      set ip : Fin M → ℝ := fun s => ∑ i, w i * (v s i : ℝ) with hip
      have hip_eq : ∀ s, ip s = w (p s) - (A.list s).value w := by
        intro s
        simp only [hip, hv, stepVec_eq, Int.cast_sub, mul_sub, sum_sub_distrib,
          listCoord_inner]
        congr 1
        simp [apply_ite (fun z : ℤ => (z : ℝ))]
      have hdev : ∑ i, w i * (((b + ∑ s ∈ T, vp s + ∑ s ∈ univ \ T, vm s) i : ℕ) - (n : ℝ) / 2)
          = ∑ i, w i * ρ i + (∑ s ∈ T, ip s - ∑ s ∈ univ \ T, ip s) / 2 := by
        simp only [hip, hρ]
        rw [sum_comm (s := T), sum_comm (s := univ \ T), ← sum_sub_distrib, sum_div,
          ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [hpt, hsplit i]
        have hv' : ∀ s, (v s i : ℝ) = (vp s i : ℝ) - vm s i := fun s => by
          rw [← hvdiff]; push_cast; ring
        simp only [hv']
        push_cast
        rw [← mul_sum, ← mul_sum]
        simp only [sum_add_distrib, sum_sub_distrib]
        ring
      rw [hdev]
      have hw : |∑ i, w i * ρ i| ≤ (∑ i, |w i|) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_div]
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have := hρabs i
        have := abs_nonneg (w i)
        nlinarith
      have hT : |∑ s ∈ T, ip s - ∑ s ∈ univ \ T, ip s| ≤ budget := by
        refine (abs_sub _ _).trans ?_
        refine ((add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))).trans ?_
        rw [add_comm, sum_sdiff (subset_univ T)]
        refine le_trans (le_of_eq ?_) A.discrepancy
        exact sum_congr rfl fun s _ => by rw [hip_eq]
      calc |∑ i, w i * ρ i + (∑ s ∈ T, ip s - ∑ s ∈ univ \ T, ip s) / 2|
          ≤ |∑ i, w i * ρ i| + |(∑ s ∈ T, ip s - ∑ s ∈ univ \ T, ip s) / 2| := abs_add_le _ _
        _ ≤ (∑ i, |w i|) / 2 + budget / 2 := by
          rw [abs_div, abs_two]
          linarith
        _ ≤ β := by linarith

/-- **The selector mask from integral allocations.** Block length `n = 2^j - 1`, `d` blocks,
per-block order `ord` with prefix intervals `[start k, start k + k]`, a lower set `I` of order
vectors, physical weights `w`, layers `layer`. If every `k ∈ I` has an integral allocation with
discrepancy budget `budget` and `budget/2 + ∑|w_i|/2 ≤ β`, then every weight function `x₀` can be
modified inside the band `|∑ w_i (u_i - n/2)| ≤ β` so that the mask vanishes on every selected
odd type, is unchanged on every even type, and complementary sums are preserved. -/
theorem selector_mask_of_intAllocation (j : ℕ) (ord start : ℕ → ℕ)
    (hord : ∀ k ≤ 2 ^ j - 1, ord k ≤ 2 ^ j - 1)
    (hstart : ∀ k ≤ 2 ^ j - 1, start k + k ≤ 2 ^ j - 1)
    (hprefix : ∀ k ≤ 2 ^ j - 1, ∀ h, start k ≤ h → h ≤ start k + k → ∃ k' ≤ k, ord k' = h)
    (I : Finset (Fin d → ℕ)) (layer : Fin d → ℕ) (w : Fin d → ℝ) (budget β : ℝ)
    (hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I) (hIbox : ∀ k ∈ I, ∀ i, k i ≤ 2 ^ j - 1)
    (halloc : ∀ k ∈ I, Nonempty (IntAllocation d (2 ^ j - 1) layer w k budget))
    (hβ : budget / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    ∃ x : (Fin d → ℕ) → ℚ,
      (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ k ∈ I, Odd (∑ i, ord (k i)) →
        typeMask (2 ^ j - 1) x (fun i => ord (k i)) = 0) :=
  selector_mask j ord start hord hstart hprefix I (weightedBand d (2 ^ j - 1) w β) layer hIlow
    hIbox (fun _ hu => (mem_weightedBand.mp hu).1) (fun u hu => weightedBand_symm u hu)
    (fun k hk => (halloc k hk).elim fun A => cube_of_intAllocation _ layer w k budget β A hβ) x₀

end Selector
