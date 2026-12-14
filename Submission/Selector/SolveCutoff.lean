import Submission.Selector.Solve

set_option autoImplicit false

/-! # The solved selector weight at the mass cutoff

`Selector.Solve.solvedWeight` under the hypotheses of the existential
theorems `selector_mask`, `selector_mask_at_cutoff` and `selector_charMask_at_cutoff`, with the
same conclusions. The weight is a function of explicit data:

* `boxList d n`: the box `[0,n]^d` as a duplicate-free list (lexicographic, block `0` first);
* `cutRows θn θd n`: the order vectors `k` of the box with `SurvivorTest.Heavy θn θd n
  (massOrd n ∘ k)` (an integer test), which are exactly the rows of `selector_mask_at_cutoff`
  at `c = θn/θd` (`mem_cutRows_iff`);
* `bandCols n w β`: the band columns `weightedBand d n w β`, in box order;
* `cutWeight θn θd j w β x₀ = solvedWeight n (massOrd n) (cutRows …) (bandCols …) x₀`,
  `n = 2^j − 1`.

Here the band test is the real test of `weightedBand`. For integer selector weights it is
equivalent to the integer word `Multiscale.SelectorBand.bandN` (`mem_weightedBand_iff`,
`bandCols_eq` in `Multiscale/SelectorBand.lean`), which `Cube/PlanStageWeightSel.lean` evaluates
on the machine.
-/

namespace Selector.Solve

open Finset Selector

variable {d : ℕ}

/-- **`selector_mask` with computed coefficients**: same hypotheses (plus duplicate-free
enumerations `Il` of `I` and `Bl` of `B`), same conclusions, for `x = solvedWeight`. -/
theorem solvedWeight_mask (j : ℕ) (ord start : ℕ → ℕ) (hord : ∀ k ≤ 2 ^ j - 1, ord k ≤ 2 ^ j - 1)
    (hstart : ∀ k ≤ 2 ^ j - 1, start k + k ≤ 2 ^ j - 1)
    (hprefix : ∀ k ≤ 2 ^ j - 1, ∀ h, start k ≤ h → h ≤ start k + k → ∃ k' ≤ k, ord k' = h)
    (I B : Finset (Fin d → ℕ)) (r : Fin d → ℕ)
    (hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I) (hIbox : ∀ k ∈ I, ∀ i, k i ≤ 2 ^ j - 1)
    (hBbox : ∀ u ∈ B, ∀ i, u i ≤ 2 ^ j - 1) (hBsymm : ∀ u ∈ B, compl (2 ^ j - 1) u ∈ B)
    (hcube : ∀ k ∈ I, CubeHyp (↑B : Set (Fin d → ℕ)) r (Finsupp.equivFunOnFinite.symm k))
    (Il Bl : List (Fin d → ℕ)) (hIl : Il.Nodup) (hIlI : ∀ k, k ∈ Il ↔ k ∈ I)
    (hBl : Bl.Nodup) (hBlB : ∀ u, u ∈ Bl ↔ u ∈ B)
    (x₀ : (Fin d → ℕ) → ℚ) :
    let x := solvedWeight (2 ^ j - 1) ord Il Bl x₀
    (∀ u ∉ B, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ k ∈ I, Odd (∑ i, ord (k i)) →
        typeMask (2 ^ j - 1) x (fun i => ord (k i)) = 0) :=
  solvedWeight_spec (2 ^ j - 1) ord I B Il Bl hIl hIlI hBl hBlB
    (fun k hk i => hord _ (hIbox k hk i)) hBbox hBsymm
    (typeRows_linearIndependent j ord start hstart hprefix I B r hIlow hIbox hBbox hcube) x₀

/-! ### The box as a list -/

/-- The box `[0,n]^d` as a list (lexicographic, block `0` most significant). -/
def boxList : (d : ℕ) → ℕ → List (Fin d → ℕ)
  | 0, _ => [Fin.elim0]
  | d + 1, n => (List.range (n + 1)).flatMap fun a =>
      (boxList d n).map fun v => (Fin.cons a v : Fin (d + 1) → ℕ)

theorem mem_boxList : ∀ {d : ℕ} {n : ℕ} {u : Fin d → ℕ}, u ∈ boxList d n ↔ ∀ i, u i ≤ n
  | 0, n, u => by
    simp only [boxList, List.mem_singleton, IsEmpty.forall_iff, iff_true]
    exact Subsingleton.elim _ _
  | d + 1, n, u => by
    simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i
      have hv' := mem_boxList.mp hv
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_succ]; exact hv' i
    · intro h
      refine ⟨u 0, Nat.lt_succ_of_le (h 0), Fin.tail u, mem_boxList.mpr fun i => h _, ?_⟩
      exact Fin.cons_self_tail u

theorem boxList_nodup : ∀ (d n : ℕ), (boxList d n).Nodup
  | 0, _ => List.nodup_singleton _
  | d + 1, n => by
    rw [boxList, List.nodup_flatMap]
    refine ⟨fun a _ => (boxList_nodup d n).map (Fin.cons_right_injective (α := fun _ => ℕ) a),
      List.nodup_range.imp fun {a b} hab => ?_⟩
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨v, _, rfl⟩ := hxa
    obtain ⟨v', _, e⟩ := hxb
    exact hab (by simpa using (congrFun e 0).symm)

/-! ### Rows by the integer heavy test, columns of the band -/

/-- The rows: order vectors of the box whose `massOrd` type passes the heavy test. -/
def cutRows (θn θd n : ℕ) : List (Fin d → ℕ) :=
  (boxList d n).filter fun k => decide (SurvivorTest.Heavy θn θd n (fun i => massOrd n (k i)))

/-- The band columns, in box order. -/
noncomputable def bandCols (n : ℕ) (w : Fin d → ℝ) (β : ℝ) : List (Fin d → ℕ) := by
  classical
  exact (boxList d n).filter fun u => decide (u ∈ weightedBand d n w β)

theorem cutRows_nodup (θn θd n : ℕ) : (cutRows (d := d) θn θd n).Nodup :=
  (boxList_nodup d n).filter _

theorem bandCols_nodup (n : ℕ) (w : Fin d → ℝ) (β : ℝ) : (bandCols n w β).Nodup := by
  classical
  unfold bandCols; exact (boxList_nodup d n).filter _

theorem mem_bandCols {n : ℕ} {w : Fin d → ℝ} {β : ℝ} {u : Fin d → ℕ} :
    u ∈ bandCols n w β ↔ u ∈ weightedBand d n w β := by
  classical
  unfold bandCols
  rw [List.mem_filter, mem_boxList, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨(mem_weightedBand.mp h).1, h⟩⟩

/-- **The integer row test is the cutoff of `selector_mask_at_cutoff`** at `c = θn/θd`. -/
theorem mem_cutRows_iff {θn θd n : ℕ} (hθd : 0 < θd) (hn : 1 ≤ n) {k : Fin d → ℕ} :
    k ∈ cutRows θn θd n ↔
      (∀ i, k i ≤ n) ∧ ∑ i, orderEntropy n (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 := by
  unfold cutRows
  rw [List.mem_filter, mem_boxList, decide_eq_true_iff]
  refine and_congr_right fun hk => ?_
  rw [SurvivorTest.heavy_iff θn θd n hθd hn _ fun i => massOrd_le hn _ (hk i)]
  rw [sum_congr rfl fun i _ => orderEntropy_eq hn (k i) (hk i)]

/-- **The solved weight at the mass cutoff.** -/
noncomputable def cutWeight (θn θd j : ℕ) (w : Fin d → ℝ) (β : ℝ) (x₀ : (Fin d → ℕ) → ℚ) :
    (Fin d → ℕ) → ℚ :=
  solvedWeight (2 ^ j - 1) (massOrd (2 ^ j - 1)) (cutRows θn θd (2 ^ j - 1))
    (bandCols (2 ^ j - 1) w β) x₀

/-- **`selector_mask_at_cutoff` with computed weights**: same hypotheses (with the cutoff
`c = θn/θd`, `θd > 0`), same conclusions, for `x = cutWeight θn θd j w β x₀`. -/
theorem cutWeight_mask_at_cutoff {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (θn θd : ℕ)
    (hθd : 0 < θd)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    let x := cutWeight θn θd j w β x₀
    (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Odd (∑ i, h i) →
        ∑ i, -Real.log ((mass (2 ^ j - 1) (h i) : ℝ) / 3 ^ (2 ^ j - 1)) / (2 ^ j - 1 : ℕ) ≤
          (θn : ℝ) / θd * d * Real.log 2 →
        typeMask (2 ^ j - 1) x h = 0) := by
  classical
  intro x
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
  obtain ⟨h1, h2, h3, h4⟩ := solvedWeight_mask j (massOrd n) (massStart n)
    (fun k hk => massOrd_le hn k hk) (fun k hk => massStart_add_le hn k hk)
    (fun k _ h h1 h2 => massOrd_prefix k h h1 h2) I (weightedBand d n w β)
    (fun i => if h : i.val < d' then layer ⟨i.val, h⟩ else 0) hIlow hIbox
    (fun _ hu => (mem_weightedBand.mp hu).1) (fun u hu => weightedBand_symm u hu) hcube
    (cutRows θn θd n) (bandCols n w β) (cutRows_nodup θn θd n) hIl (bandCols_nodup n w β)
    (fun u => mem_bandCols) x₀
  refine ⟨h1, h2, h3, fun h hh hodd hmass => ?_⟩
  have hex : ∀ i, ∃ k ≤ n, massOrd n k = h i := fun i => massOrd_surj hn (h i) (hh i)
  choose k hkn hkh using hex
  have hkI : k ∈ I := by
    refine mem_filter.mpr ⟨mem_box.mpr hkn, ?_⟩
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) hmass
    rw [orderEntropy_eq hn _ (hkn i), hkh i]
  have := h4 k hkI (by simpa [hkh] using hodd)
  simp only [hkh] at this
  exact this

/-- **`selector_charMask_at_cutoff` with computed weights.** -/
theorem cutWeight_charMask_at_cutoff {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (θn θd : ℕ)
    (hθd : 0 < θd)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ (θn : ℝ) / θd * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    let x := cutWeight θn θd j w β x₀
    (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ D : Fin d → Finset (Fin (2 ^ j - 1)), Even (∑ i, (D i).card) →
        charMask x D = charMask x₀ D) ∧
      (∀ D : Fin d → Finset (Fin (2 ^ j - 1)), Odd (∑ i, (D i).card) →
        ∑ i, -Real.log ((mass (2 ^ j - 1) (D i).card : ℝ) / 3 ^ (2 ^ j - 1)) /
          (2 ^ j - 1 : ℕ) ≤ (θn : ℝ) / θd * d * Real.log 2 →
        charMask x D = 0) := by
  intro x
  obtain ⟨h1, h2, h3, h4⟩ := cutWeight_mask_at_cutoff hd j hj θn θd hθd layer t w E W η β maxLen
    hW hw1 hη halloc hβ x₀
  have hbox : ∀ D : Fin d → Finset (Fin (2 ^ j - 1)), ∀ i, countType D i ≤ 2 ^ j - 1 :=
    fun D i => by have := card_le_univ (D i); simpa [countType] using this
  refine ⟨h1, h2, fun D hD => ?_, fun D hD hm => ?_⟩
  · rw [charMask_eq, charMask_eq, h3 _ (hbox D) hD]
  · rw [charMask_eq, h4 _ (hbox D) hD hm, mul_zero]

end Selector.Solve
