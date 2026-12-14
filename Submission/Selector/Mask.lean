import Submission.Selector.Rank

/-!
# The antisymmetric mask on the band

interpolation.md, "The necessary rank statement": full rational row rank on the prescribed
rows lets us adjust the odd rows arbitrarily while fixing every even row, by antisymmetrizing
the coefficients over complementary columns `u ↔ n - u` inside a symmetric band.

The mask of a weight function `x` on count types is recorded at the level of difference types:
`typeMask n x h = ∑_{u ∈ [0,n]^d} x(u) A_{h,u}`. (The character-level mask is
`P(D) = 2^{1-L} ∑_U x(type U) χ_U(D) = 2^{1-L} typeMask n x (type D)`, because summing the
characters of a fixed count type `u` at a difference of type `h` gives `A_{h,u}`.)
-/

namespace Selector

open Finset

variable {d : ℕ}

/-- The complementary count vector `n - u`. -/
def compl (n : ℕ) (u : Fin d → ℕ) : Fin d → ℕ := fun i => n - u i

/-- The box `[0,n]^d` of count vectors. -/
def box (d n : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => range (n + 1)

theorem mem_box {n : ℕ} {u : Fin d → ℕ} : u ∈ box d n ↔ ∀ i, u i ≤ n := by
  simp [box]

theorem compl_compl {n : ℕ} {u : Fin d → ℕ} (hu : ∀ i, u i ≤ n) : compl n (compl n u) = u := by
  funext i; simp only [compl]; have := hu i; omega

theorem compl_mem_box {n : ℕ} (u : Fin d → ℕ) : compl n u ∈ box d n :=
  mem_box.mpr fun _ => Nat.sub_le _ _

/-- The mask at difference type `h`. -/
noncomputable def typeMask (n : ℕ) (x : (Fin d → ℕ) → ℚ) (h : Fin d → ℕ) : ℚ :=
  ∑ u ∈ box d n, x u * typeEntry n h u

theorem typeEntry_compl (n : ℕ) (h u : Fin d → ℕ) (hh : ∀ i, h i ≤ n) (hu : ∀ i, u i ≤ n) :
    typeEntry n h (compl n u) = (-1) ^ (∑ i, h i) * typeEntry n h u := by
  unfold typeEntry compl
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => kraw_coeff_complement n (h i) (u i) (hh i) (hu i)

/-- Reindexing a symmetric set by complements. -/
theorem sum_compl {n : ℕ} (S : Finset (Fin d → ℕ)) (hS : ∀ u ∈ S, ∀ i, u i ≤ n)
    (hsymm : ∀ u ∈ S, compl n u ∈ S) (f : (Fin d → ℕ) → ℚ) :
    ∑ u ∈ S, f (compl n u) = ∑ u ∈ S, f u :=
  sum_nbij' (compl n) (compl n) hsymm hsymm (fun u hu => compl_compl (hS u hu))
    (fun u hu => compl_compl (hS u hu)) (fun _ _ => rfl)

/-- Linearly independent rows give a surjective coefficient map. -/
theorem exists_coeffs_of_linearIndependent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → κ → ℚ) (hli : LinearIndependent ℚ rows) (t : ι → ℚ) :
    ∃ c : κ → ℚ, ∀ k, ∑ u, c u * rows k u = t k := by
  classical
  let M : Matrix ι κ ℚ := fun k u => rows k u
  have hrank : Module.finrank ℚ (LinearMap.range M.mulVecLin) = Module.finrank ℚ (ι → ℚ) := by
    have := Matrix.rank_eq_finrank_span_row M
    unfold Matrix.rank at this
    rw [this, Module.finrank_fintype_fun_eq_card]
    exact finrank_span_eq_card hli
  have htop := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨c, fun k => ?_⟩
  rw [← hc, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, M]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- **The selector mask** (interpolation.md). Assume the hypotheses of
`typeRows_linearIndependent`, that `ord` maps `[0,n]` into itself and that the band `B` is
symmetric under complements. Then every weight function `x₀` on count types can be modified
inside `B` to a weight function `x` such that

* `x = x₀` outside `B`, and `x(u) + x(n-u) = x₀(u) + x₀(n-u)` for every count vector `u`
  (so `x(u) + x(n-u) = 1` if this holds for `x₀`);
* the mask is unchanged at every even difference type;
* the mask vanishes at every selected odd difference type `ord ∘ k`, `k ∈ I`. -/
theorem selector_mask (j : ℕ) (ord start : ℕ → ℕ) (hord : ∀ k ≤ 2 ^ j - 1, ord k ≤ 2 ^ j - 1)
    (hstart : ∀ k ≤ 2 ^ j - 1, start k + k ≤ 2 ^ j - 1)
    (hprefix : ∀ k ≤ 2 ^ j - 1, ∀ h, start k ≤ h → h ≤ start k + k → ∃ k' ≤ k, ord k' = h)
    (I B : Finset (Fin d → ℕ)) (r : Fin d → ℕ)
    (hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I) (hIbox : ∀ k ∈ I, ∀ i, k i ≤ 2 ^ j - 1)
    (hBbox : ∀ u ∈ B, ∀ i, u i ≤ 2 ^ j - 1) (hBsymm : ∀ u ∈ B, compl (2 ^ j - 1) u ∈ B)
    (hcube : ∀ k ∈ I, CubeHyp (↑B : Set (Fin d → ℕ)) r (Finsupp.equivFunOnFinite.symm k))
    (x₀ : (Fin d → ℕ) → ℚ) :
    ∃ x : (Fin d → ℕ) → ℚ,
      (∀ u ∉ B, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ k ∈ I, Odd (∑ i, ord (k i)) →
        typeMask (2 ^ j - 1) x (fun i => ord (k i)) = 0) := by
  classical
  set n := 2 ^ j - 1
  have hli := typeRows_linearIndependent j ord start hstart hprefix I B r hIlow hIbox hBbox hcube
  obtain ⟨c₀, hc₀⟩ := exists_coeffs_of_linearIndependent _ hli
    (fun k : I => -typeMask n x₀ (fun i => ord (k.1 i)))
  set c₀' : (Fin d → ℕ) → ℚ := fun u => if h : u ∈ B then c₀ ⟨u, h⟩ else 0 with hc₀'
  set c : (Fin d → ℕ) → ℚ := fun u => if u ∈ B then (c₀' u - c₀' (compl n u)) / 2 else 0
    with hc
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
  -- sums of `c` over the box reduce to `B`
  have hsumB : ∀ f : (Fin d → ℕ) → ℚ,
      ∑ u ∈ box d n, c u * f u = ∑ u ∈ B, c u * f u := by
    intro f
    symm
    refine sum_subset hBsub fun u _ hu => ?_
    rw [hcB u hu, zero_mul]
  refine ⟨fun u => x₀ u + c u, fun u hu => by simp [hcB u hu], fun u hu => ?_, ?_, ?_⟩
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
    have hh : ∀ i, ord (k i) ≤ n := fun i => hord _ (hIbox k hk i)
    set A : (Fin d → ℕ) → ℚ := fun u => (typeEntry n (fun i => ord (k i)) u : ℚ) with hA
    have hsol : ∑ u ∈ B, c₀' u * A u = -typeMask n x₀ (fun i => ord (k i)) := by
      rw [← hc₀ ⟨k, hk⟩, ← sum_coe_sort B]
      refine sum_congr rfl fun u _ => ?_
      simp only [hc₀', dite_eq_left u.2, typeRow, hA]
      rfl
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

end Selector
