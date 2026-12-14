import Submission.Selector.Mask

/-!
# Character sums over count types

The `L = d n` coordinates are split into `d` blocks of `n`; a subset `U` of the coordinates is
given blockwise as `U : Fin d → Finset (Fin n)`, its count type is `i ↦ |U_i|`, and the
character `χ_U(D) = (-1)^{|U ∩ D|} = ∏_i (-1)^{|U_i ∩ D_i|}`. Summing the characters of a fixed
count type `u` at `D` gives the type matrix entry `A_{type D, u}`
(interpolation.md, "The necessary rank statement"). Hence the mask
`2^{1-L} ∑_U x(type U) χ_U(D)` equals `2^{1-L} typeMask n x (type D)` (`charMask_eq`).
-/

namespace Selector

open Finset Polynomial

theorem prod_sign_X (n : ℕ) (D V : Finset (Fin n)) :
    ∏ a ∈ V, (if a ∈ D then -X else X : ℤ[X]) = C ((-1 : ℤ) ^ (V ∩ D).card) * X ^ V.card := by
  classical
  have : ∀ a ∈ V, (if a ∈ D then -X else X : ℤ[X]) = C (if a ∈ D then (-1 : ℤ) else 1) * X :=
    fun a _ => by split_ifs <;> simp
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, ← map_prod, prod_ite, prod_const,
    prod_const_one, mul_one, filter_mem_eq_inter]

/-- One block: `∑_{|V| = u} (-1)^{|V ∩ D|} = [X^u] (1-X)^{|D|} (1+X)^{n-|D|}`. -/
theorem block_char_sum (n : ℕ) (D : Finset (Fin n)) (u : ℕ) :
    ∑ V ∈ powersetCard u (univ : Finset (Fin n)), ((-1 : ℤ) ^ (V ∩ D).card) =
      (kraw n D.card).coeff u := by
  classical
  have hgen : ∏ a : Fin n, ((if a ∈ D then -X else X : ℤ[X]) + 1) = kraw n D.card := by
    unfold kraw
    rw [← prod_filter_mul_prod_filter_not univ (fun a => a ∈ D)]
    have h1 : ∏ a ∈ univ.filter (fun a => a ∈ D), ((if a ∈ D then -X else X : ℤ[X]) + 1) =
        ∏ a ∈ univ.filter (fun a => a ∈ D), (1 - X : ℤ[X]) :=
      prod_congr rfl fun a ha => by rw [ite_eq_left (mem_filter.mp ha).2]; ring
    have h2 : ∏ a ∈ univ.filter (fun a => a ∉ D), ((if a ∈ D then -X else X : ℤ[X]) + 1) =
        ∏ a ∈ univ.filter (fun a => a ∉ D), (1 + X : ℤ[X]) :=
      prod_congr rfl fun a ha => by rw [ite_eq_right (mem_filter.mp ha).2]; ring
    rw [h1, h2, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
      filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ D), card_univ,
      Fintype.card_fin]
  have hexp : ∏ a : Fin n, ((if a ∈ D then -X else X : ℤ[X]) + 1) =
      ∑ V ∈ (univ : Finset (Fin n)).powerset, C ((-1 : ℤ) ^ (V ∩ D).card) * X ^ V.card := by
    rw [prod_add]
    refine sum_congr rfl fun V _ => ?_
    rw [prod_const_one, mul_one, prod_sign_X]
  rw [← hgen, hexp, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, powersetCard_eq_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext V; simp [eq_comm]

/-- The count type of a blockwise subset. -/
def countType {d n : ℕ} (U : Fin d → Finset (Fin n)) : Fin d → ℕ := fun i => (U i).card

/-- The character `χ_U(D) = (-1)^{|U ∩ D|}`, blockwise. -/
def chi {d n : ℕ} (U D : Fin d → Finset (Fin n)) : ℚ := ∏ i, (-1 : ℚ) ^ (U i ∩ D i).card

/-- **Character sums over count types**: `∑_U x(type U) χ_U(D) = typeMask n x (type D)`. -/
theorem charSum_eq_typeMask {d n : ℕ} (x : (Fin d → ℕ) → ℚ) (D : Fin d → Finset (Fin n)) :
    ∑ U : Fin d → Finset (Fin n), x (countType U) * chi U D = typeMask n x (countType D) := by
  classical
  unfold typeMask typeEntry
  have hmaps : ∀ U ∈ (univ : Finset (Fin d → Finset (Fin n))), countType U ∈ box d n :=
    fun U _ => mem_box.mpr fun i => by
      have := card_le_univ (U i); simpa [countType] using this
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u _ => ?_
  have hfib : (univ : Finset (Fin d → Finset (Fin n))).filter (fun U => countType U = u) =
      Fintype.piFinset fun i => powersetCard (u i) univ := by
    ext U
    simp [Fintype.mem_piFinset, mem_powersetCard, countType, funext_iff]
  rw [hfib]
  have hx : ∀ U ∈ Fintype.piFinset (fun i => powersetCard (u i) (univ : Finset (Fin n))),
      x (countType U) * chi U D = x u * chi U D := fun U hU => by
    congr 2
    funext i
    exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).2
  rw [sum_congr rfl hx, ← mul_sum]
  congr 1
  have hb : ∀ i, (((kraw n (D i).card).coeff (u i) : ℤ) : ℚ) =
      ∑ V ∈ powersetCard (u i) (univ : Finset (Fin n)), (-1 : ℚ) ^ (V ∩ D i).card := by
    intro i; rw [← block_char_sum]; push_cast; rfl
  rw [Int.cast_prod]
  simp only [countType]
  rw [prod_congr rfl (fun i _ => hb i), prod_univ_sum]
  rfl

/-- The character-level mask `P(D) = 2^{1-L} ∑_U x(type U) χ_U(D)`. -/
noncomputable def charMask {d n : ℕ} (x : (Fin d → ℕ) → ℚ) (D : Fin d → Finset (Fin n)) : ℚ :=
  2 ^ (1 : ℤ) / 2 ^ (d * n) * ∑ U : Fin d → Finset (Fin n), x (countType U) * chi U D

theorem charMask_eq {d n : ℕ} (x : (Fin d → ℕ) → ℚ) (D : Fin d → Finset (Fin n)) :
    charMask x D = 2 ^ (1 : ℤ) / 2 ^ (d * n) * typeMask n x (countType D) := by
  rw [charMask, charSum_eq_typeMask]

end Selector
