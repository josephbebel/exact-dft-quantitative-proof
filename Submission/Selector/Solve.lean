import Submission.Selector.SolveGram
import Submission.Selector.Final
import Submission.Selector.SurvivorTest

set_option autoImplicit false

/-! # The solved selector weight

Phase B, step B5 (`notes/dft-phaseB-design.md`, decision (a)). `Selector.selector_mask` gets
its correction coefficients `c₀` from `exists_coeffs_of_linearIndependent`, an existence
statement. Here `c₀` is computed: rows `I` and columns `B` are enumerated by lists `Il`, `Bl`
(RAM tapes), the system is `M(r,c) = typeEntry n (ord ∘ Il[r]) Bl[c]`,
`t(r) = −typeMask n x₀ (ord ∘ Il[r])`, and

* `c₀ = Mᵀ G⁻¹ t` (`gramSolve`: Gram table, elimination without pivoting, `Mᵀ y`);
* `c(u) = (c₀(u) − c₀(n−u))/2` on `B` (antisymmetrization), `x = x₀ + c` (`solvedWeight`).

* `solvedWeight_spec`: if the rows are independent on `B` (and `B` is a symmetric subset of
  the box), `solvedWeight` meets the four conclusions of `selector_mask`.
* `solvedWeight_mask`: the same under exactly the hypotheses of `selector_mask`.
* `cutWeight`: rows by the integer heavy test `SurvivorTest.Heavy` on `massOrd`, enumerated
  from `boxList`; `cutWeight_mask_at_cutoff` / `cutWeight_charMask_at_cutoff` are
  `selector_mask_at_cutoff` / `selector_charMask_at_cutoff` with `x := cutWeight …` and
  `c = θn/θd`.
-/

namespace Selector.Solve

open Finset Selector

variable {d : ℕ}

/-! ### Enumerations -/

/-- Sums over an enumerated finset are sums over list positions. -/
theorem sum_enum {β : Type*} [AddCommMonoid β] (l : List (Fin d → ℕ)) (hl : l.Nodup)
    (S : Finset (Fin d → ℕ)) (hS : ∀ u, u ∈ l ↔ u ∈ S) (f : (Fin d → ℕ) → β) :
    ∑ u ∈ S, f u = ∑ c ∈ range l.length, f (l.getD c 0) := by
  classical
  have hS' : S = l.toFinset := by ext u; simp [hS]
  rw [hS', List.sum_toFinset f hl, ← Fin.sum_univ_fun_getElem, Finset.sum_range]
  exact sum_congr rfl fun c _ => by rw [List.getD_eq_getElem _ _ c.2]

theorem getD_mem (l : List (Fin d → ℕ)) {c : ℕ} (hc : c < l.length) : l.getD c 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc

theorem idxOf_getD (l : List (Fin d → ℕ)) (hl : l.Nodup) {c : ℕ} (hc : c < l.length) :
    l.idxOf (l.getD c 0) = c := by
  rw [List.getD_eq_getElem _ _ hc]; exact hl.idxOf_getElem c hc

theorem getD_idxOf (l : List (Fin d → ℕ)) {u : Fin d → ℕ} (hu : u ∈ l) :
    l.getD (l.idxOf u) 0 = u := by
  have h := List.idxOf_lt_length_iff.mpr hu
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_idxOf h

/-! ### The system and the solved weight -/

/-- The difference type of row `r`: `ord ∘ Il[r]`. -/
def rowType (ord : ℕ → ℕ) (Il : List (Fin d → ℕ)) (r : ℕ) : Fin d → ℕ :=
  fun i => ord ((Il.getD r 0) i)

/-- The system table `M(r,c) = A_{ord ∘ Il[r], Bl[c]}`. -/
noncomputable def sysM (n : ℕ) (ord : ℕ → ℕ) (Il Bl : List (Fin d → ℕ)) : ℕ → ℕ → ℚ :=
  fun r c => (typeEntry n (rowType ord Il r) (Bl.getD c 0) : ℚ)

/-- The right side `t(r) = −typeMask n x₀ (ord ∘ Il[r])`. -/
noncomputable def sysRhs (n : ℕ) (ord : ℕ → ℕ) (Il : List (Fin d → ℕ))
    (x₀ : (Fin d → ℕ) → ℚ) : ℕ → ℚ :=
  fun r => -typeMask n x₀ (rowType ord Il r)

/-- The column coefficients `c₀ = Mᵀ G⁻¹ t` (indexed by column position). -/
noncomputable def coef0 (n : ℕ) (ord : ℕ → ℕ) (Il Bl : List (Fin d → ℕ))
    (x₀ : (Fin d → ℕ) → ℚ) : ℕ → ℚ :=
  gramSolve Il.length Bl.length (sysM n ord Il Bl) (sysRhs n ord Il x₀)

/-- A column table read at the position of `u` in `Bl`, and `0` off `Bl`. -/
def colVal (Bl : List (Fin d → ℕ)) (f : ℕ → ℚ) (u : Fin d → ℕ) : ℚ :=
  if u ∈ Bl then f (Bl.idxOf u) else 0

/-- **The solved weight**: `x(u) = x₀(u) + (c₀(u) − c₀(n−u))/2` on `Bl`, `x₀(u)` elsewhere. -/
noncomputable def solvedWeight (n : ℕ) (ord : ℕ → ℕ) (Il Bl : List (Fin d → ℕ))
    (x₀ : (Fin d → ℕ) → ℚ) (u : Fin d → ℕ) : ℚ :=
  if u ∈ Bl then
    x₀ u + (colVal Bl (coef0 n ord Il Bl x₀) u - colVal Bl (coef0 n ord Il Bl x₀) (compl n u)) / 2
  else x₀ u

/-- Independent type rows on `B` give independent rows of the list system. -/
theorem rowsIndep_of_li (n : ℕ) (ord : ℕ → ℕ) (I B : Finset (Fin d → ℕ))
    (Il Bl : List (Fin d → ℕ)) (hIl : Il.Nodup) (hIlI : ∀ k, k ∈ Il ↔ k ∈ I)
    (hBlB : ∀ u, u ∈ Bl ↔ u ∈ B)
    (hli : LinearIndependent ℚ (fun k : I => typeRow n B (fun i => ord (k.1 i)))) :
    RowsIndep Il.length Bl.length (sysM n ord Il Bl) := by
  classical
  intro v hv r hr
  rw [Fintype.linearIndependent_iff] at hli
  have hz := hli (fun k => v (Il.idxOf k.1)) ?_ ⟨Il.getD r 0, (hIlI _).mp (getD_mem Il hr)⟩
  · dsimp only at hz
    rwa [idxOf_getD Il hIl hr] at hz
  funext ⟨u, hu⟩
  have huBl := (hBlB u).mpr hu
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, typeRow]
  rw [Finset.sum_coe_sort I (fun k => v (Il.idxOf k) * (typeEntry n (fun i => ord (k i)) u : ℚ)),
    sum_enum Il hIl I hIlI]
  have := hv (Bl.idxOf u) (List.idxOf_lt_length_iff.mpr huBl)
  rw [← this]
  refine sum_congr rfl fun c hc => ?_
  rw [idxOf_getD Il hIl (mem_range.mp hc)]
  simp only [sysM, getD_idxOf Bl huBl]
  rfl

/-- The solved coefficients solve the list system on every row. -/
theorem coef0_spec (n : ℕ) (ord : ℕ → ℕ) (Il Bl : List (Fin d → ℕ))
    (hind : RowsIndep Il.length Bl.length (sysM n ord Il Bl)) (x₀ : (Fin d → ℕ) → ℚ) :
    ∀ r < Il.length, ∑ c ∈ range Bl.length, sysM n ord Il Bl r c * coef0 n ord Il Bl x₀ c =
      -typeMask n x₀ (rowType ord Il r) :=
  gramSolve_spec hind _

/-- **The solved weight meets the conclusions of `selector_mask`**, given independent rows. -/
theorem solvedWeight_spec (n : ℕ) (ord : ℕ → ℕ) (I B : Finset (Fin d → ℕ))
    (Il Bl : List (Fin d → ℕ)) (hIl : Il.Nodup) (hIlI : ∀ k, k ∈ Il ↔ k ∈ I)
    (hBl : Bl.Nodup) (hBlB : ∀ u, u ∈ Bl ↔ u ∈ B)
    (hord : ∀ k ∈ I, ∀ i, ord (k i) ≤ n)
    (hBbox : ∀ u ∈ B, ∀ i, u i ≤ n) (hBsymm : ∀ u ∈ B, compl n u ∈ B)
    (hli : LinearIndependent ℚ (fun k : I => typeRow n B (fun i => ord (k.1 i))))
    (x₀ : (Fin d → ℕ) → ℚ) :
    (∀ u ∉ B, solvedWeight n ord Il Bl x₀ u = x₀ u) ∧
      (∀ u ∈ box d n, solvedWeight n ord Il Bl x₀ u +
        solvedWeight n ord Il Bl x₀ (compl n u) = x₀ u + x₀ (compl n u)) ∧
      (∀ h, (∀ i, h i ≤ n) → Even (∑ i, h i) →
        typeMask n (solvedWeight n ord Il Bl x₀) h = typeMask n x₀ h) ∧
      (∀ k ∈ I, Odd (∑ i, ord (k i)) →
        typeMask n (solvedWeight n ord Il Bl x₀) (fun i => ord (k i)) = 0) := by
  classical
  have hind := rowsIndep_of_li n ord I B Il Bl hIl hIlI hBlB hli
  have hc₀ := coef0_spec n ord Il Bl hind x₀
  set c₀' : (Fin d → ℕ) → ℚ := colVal Bl (coef0 n ord Il Bl x₀) with hc₀'
  set c : (Fin d → ℕ) → ℚ := fun u => if u ∈ B then (c₀' u - c₀' (compl n u)) / 2 else 0
    with hc
  have hx : ∀ u, solvedWeight n ord Il Bl x₀ u = x₀ u + c u := by
    intro u
    by_cases hu : u ∈ B
    · simp [solvedWeight, (hBlB u).mpr hu, hc, hu, hc₀']
    · simp [solvedWeight, mt (hBlB u).mp hu, hc, hu]
  have hxe : solvedWeight n ord Il Bl x₀ = fun u => x₀ u + c u := funext hx
  rw [hxe]
  have hBsub : B ⊆ box d n := fun u hu => mem_box.mpr (hBbox u hu)
  have hcB : ∀ u ∉ B, c u = 0 := fun u hu => by simp [hc, hu]
  have hcanti : ∀ u ∈ box d n, c (compl n u) = -c u := by
    intro u hu
    have hu' := mem_box.mp hu
    by_cases huB : u ∈ B
    · have hcB' := hBsymm u huB
      simp only [hc, huB, hcB', ite_true, compl_compl hu']
      ring
    · have : compl n u ∉ B := fun h => huB (by simpa [compl_compl hu'] using hBsymm _ h)
      rw [hcB u huB, hcB _ this, neg_zero]
  have hsumB : ∀ f : (Fin d → ℕ) → ℚ,
      ∑ u ∈ box d n, c u * f u = ∑ u ∈ B, c u * f u := by
    intro f
    symm
    refine sum_subset hBsub fun u _ hu => ?_
    rw [hcB u hu, zero_mul]
  refine ⟨fun u hu => by simp [hcB u hu], fun u hu => ?_, ?_, ?_⟩
  · show x₀ u + c u + (x₀ (compl n u) + c (compl n u)) = _
    rw [hcanti u hu]; ring
  · intro h hh heven
    unfold typeMask
    simp_rw [add_mul]
    rw [sum_add_distrib, add_eq_left]
    have hS := sum_compl (n := n) (box d n) (fun u hu => mem_box.mp hu)
      (fun u _ => compl_mem_box u) (fun u => c u * typeEntry n h u)
    have hneg : ∑ u ∈ box d n, c (compl n u) * (typeEntry n h (compl n u) : ℚ) =
        -∑ u ∈ box d n, c u * (typeEntry n h u : ℚ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u hu => ?_
      rw [hcanti u hu, typeEntry_compl n h u hh (mem_box.mp hu), heven.neg_one_pow]
      push_cast; ring
    rw [hneg] at hS
    linarith
  · intro k hk hodd
    have hh : ∀ i, ord (k i) ≤ n := hord k hk
    set A : (Fin d → ℕ) → ℚ := fun u => (typeEntry n (fun i => ord (k i)) u : ℚ) with hA
    have hkIl := (hIlI k).mpr hk
    set r := Il.idxOf k with hr
    have hrlt : r < Il.length := List.idxOf_lt_length_iff.mpr hkIl
    have hrow : rowType ord Il r = fun i => ord (k i) := by
      funext i; simp only [rowType, hr, getD_idxOf Il hkIl]
    have hsol : ∑ u ∈ B, c₀' u * A u = -typeMask n x₀ (fun i => ord (k i)) := by
      rw [← hrow, ← hc₀ r hrlt, sum_enum Bl hBl B hBlB]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [hc₀', colVal, getD_mem Bl hj', ite_true, idxOf_getD Bl hBl hj', sysM, hA, hrow]
      ring
    have hflip : ∑ u ∈ B, c₀' (compl n u) * A u = -∑ u ∈ B, c₀' u * A u := by
      have := sum_compl (n := n) B hBbox hBsymm (fun u => c₀' u * A (compl n u))
      beta_reduce at this
      rw [← sum_neg_distrib]
      have h2 : ∑ u ∈ B, c₀' (compl n u) * A u = ∑ u ∈ B, c₀' u * A (compl n u) := by
        rw [← this]
        refine sum_congr rfl fun u hu => ?_
        rw [compl_compl (hBbox u hu)]
      rw [h2]
      refine sum_congr rfl fun u hu => ?_
      simp only [hA]
      rw [typeEntry_compl n _ u hh (hBbox u hu), hodd.neg_one_pow]
      push_cast; ring
    unfold typeMask
    simp_rw [add_mul]
    rw [sum_add_distrib, hsumB A]
    have : ∑ u ∈ B, c u * A u = ∑ u ∈ B, c₀' u * A u := by
      have : ∑ u ∈ B, c u * A u =
          (∑ u ∈ B, c₀' u * A u - ∑ u ∈ B, c₀' (compl n u) * A u) / 2 := by
        rw [← sum_sub_distrib, sum_div]
        refine sum_congr rfl fun u hu => ?_
        simp only [hc, hu, ite_true]
        ring
      rw [this, hflip]; ring
    rw [this, hsol]
    unfold typeMask
    ring

end Selector.Solve
