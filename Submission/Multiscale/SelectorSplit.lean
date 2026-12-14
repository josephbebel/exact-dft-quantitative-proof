import Submission.Multiscale.ChargedMask
import Submission.Selector.Characters
import Submission.Selector.SurvivorTest

set_option autoImplicit false

/-! # Position sets as the selector's blockwise sets

The selector (`Selector.charMask`, `Selector.selector_charMask_at_cutoff`) works on blockwise
sets `D : Fin d → Finset (Fin n)`, the multiscale shapes on position sets `D : Finset (Fin L)`.
An equivalence `e : Fin L ≃ Fin d × Fin n` turns one into the other (`split`, an equivalence
`splitEquiv` of the set lattices). Under it

* `|D| = Σ_i |split D i|` and `χ_U(D)` is the selector's blockwise character;
* the weighted mask of a type weight is the selector's character mask:
  `Pw (x ∘ typeOf) D = charMask x (split D)` (`Pw_typeOf`);
* complementary type weights (`x u + x (n−u) = 1` on the box) give `Complementary (x ∘ typeOf)`;
* the selector's cancellation of odd non-surviving types gives the shape obligation
  `surv_cancel` (`surv_cancel_of_charMask`);
* the base weight `x0 rw n` on types (lighter half by type weight `Σ rw_i u_i`, ties split) is
  complementary on the box (`x0_compl`, `complementary_x0`), and for position weights constant
  on blocks it is the split-tie weight `ChargedMask.half` (`half_eq_x0`), of band `0`
  (`coeffw_x0_support`).

Nothing here depends on the order of the blocks; the concrete cube equivalence (reversed
block order) is `Cube.SelectorCore.eqv`. -/

namespace Multiscale.SelectorSplit
open Finset

variable {L d n : ℕ} (e : Fin L ≃ Fin d × Fin n)

/-- Block `i` of a position set, as a subset of `Fin n`. -/
def split (D : Finset (Fin L)) : Fin d → Finset (Fin n) :=
  fun i => univ.filter fun a => e.symm (i, a) ∈ D

/-- Gluing blockwise sets into a position set. -/
def glue (E : Fin d → Finset (Fin n)) : Finset (Fin L) :=
  univ.filter fun p => (e p).2 ∈ E (e p).1

theorem mem_split {D : Finset (Fin L)} {i : Fin d} {a : Fin n} :
    a ∈ split e D i ↔ e.symm (i, a) ∈ D := by simp [split]

theorem split_glue (E : Fin d → Finset (Fin n)) : split e (glue e E) = E := by
  funext i; ext a; simp [split, glue]

theorem glue_split (D : Finset (Fin L)) : glue e (split e D) = D := by
  ext p; simp [split, glue]

/-- `split` is an equivalence of the set lattices. -/
def splitEquiv : Finset (Fin L) ≃ (Fin d → Finset (Fin n)) where
  toFun := split e
  invFun := glue e
  left_inv := glue_split e
  right_inv := split_glue e

theorem split_inter (U D : Finset (Fin L)) :
    split e (U ∩ D) = fun i => split e U i ∩ split e D i := by
  funext i; ext a; simp [split]

theorem split_compl (U : Finset (Fin L)) : split e Uᶜ = fun i => (split e U i)ᶜ := by
  funext i; ext a; simp [split]

theorem card_eq_sum (D : Finset (Fin L)) : D.card = ∑ i, (split e D i).card := by
  classical
  have h1 : D.card = ∑ p : Fin L, if p ∈ D then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]; rfl
  rw [h1, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole]
  simp [split]

include e in
theorem L_eq : L = d * n := by
  simpa using Fintype.card_congr e

/-- The count type of a position set: `i ↦ |split D i|`. -/
def typeOf (D : Finset (Fin L)) : Fin d → ℕ := Selector.countType (split e D)

theorem typeOf_le (D : Finset (Fin L)) (i : Fin d) : typeOf e D i ≤ n := by
  have := card_le_univ (split e D i)
  simpa [typeOf, Selector.countType] using this

theorem typeOf_mem_box (D : Finset (Fin L)) : typeOf e D ∈ Selector.box d n :=
  Selector.mem_box.mpr (typeOf_le e D)

theorem typeOf_compl (U : Finset (Fin L)) : typeOf e Uᶜ = Selector.compl n (typeOf e U) := by
  funext i
  simp only [typeOf, Selector.countType, Selector.compl, split_compl, card_compl,
    Fintype.card_fin]

theorem card_eq_sum_typeOf (D : Finset (Fin L)) : D.card = ∑ i, typeOf e D i :=
  card_eq_sum e D

/-- The shape's character is the selector's blockwise character. -/
theorem chi_split (U D : Finset (Fin L)) :
    ChargedMask.chi U D = Selector.chi (split e U) (split e D) := by
  unfold ChargedMask.chi Selector.chi
  rw [card_eq_sum e (U ∩ D), split_inter, prod_pow_eq_pow_sum]

/-- **The weighted mask of a type weight is the selector's character mask.** -/
theorem Pw_typeOf (hL : 0 < L) (x : (Fin d → ℕ) → ℚ) (D : Finset (Fin L)) :
    ChargedMask.Pw (fun U => x (typeOf e U)) D = Selector.charMask x (split e D) := by
  unfold ChargedMask.Pw Selector.charMask
  have hs : ∑ U : Finset (Fin L), x (typeOf e U) * ChargedMask.chi U D =
      ∑ E : Fin d → Finset (Fin n), x (Selector.countType E) * Selector.chi E (split e D) := by
    refine Fintype.sum_equiv (splitEquiv e) _ _ fun U => ?_
    rw [chi_split e]; rfl
  rw [hs, ← L_eq e]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, zpow_one, inv_pow]
  field_simp

/-- Complementary type weights give a complementary shape weight. -/
theorem complementary_typeOf (x : (Fin d → ℕ) → ℚ)
    (hx : ∀ u ∈ Selector.box d n, x u + x (Selector.compl n u) = 1) :
    ChargedMask.Complementary (fun U => x (typeOf e U)) := fun U => by
  simp only [typeOf_compl]
  exact hx _ (typeOf_mem_box e U)

/-! ### The base weight `x₀` on types

With per-block weights `rw : Fin d → ℕ` (the coordinate bits `r_i`), the weight of a set is
the type weight `Σ_i rw_i u_i` of its type. The split-tie lighter half `ChargedMask.half` is
then the type weight `x0 rw n`: `2·x0 u = 2·[2ω(u) < ω(n)] + [2ω(u) = ω(n)]`. -/

/-- The weight `Σ_i rw_i u_i` of a type. -/
def typeWeight (rw : Fin d → ℕ) (u : Fin d → ℕ) : ℕ := ∑ i, rw i * u i

/-- **The base weight `x₀` on types**: the lighter half, ties split. -/
def x0 (rw : Fin d → ℕ) (n : ℕ) (u : Fin d → ℕ) : ℚ :=
  (((if 2 * typeWeight rw u < typeWeight rw (fun _ => n) then 2 else 0) +
    (if 2 * typeWeight rw u = typeWeight rw (fun _ => n) then 1 else 0) : ℕ) : ℚ) / 2

theorem typeWeight_compl (rw : Fin d → ℕ) (n : ℕ) (u : Fin d → ℕ) (hu : u ∈ Selector.box d n) :
    typeWeight rw u + typeWeight rw (Selector.compl n u) = typeWeight rw (fun _ => n) := by
  unfold typeWeight Selector.compl
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := Selector.mem_box.1 hu i
  rw [← mul_add, Nat.add_sub_cancel' this]

/-- **`x₀` is complementary on the box.** -/
theorem x0_compl (rw : Fin d → ℕ) (n : ℕ) (u : Fin d → ℕ) (hu : u ∈ Selector.box d n) :
    x0 rw n u + x0 rw n (Selector.compl n u) = 1 := by
  have h := typeWeight_compl rw n u hu
  unfold x0
  by_cases h1 : 2 * typeWeight rw u < typeWeight rw (fun _ => n)
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  · by_cases h2 : 2 * typeWeight rw u = typeWeight rw (fun _ => n)
    · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega)]; norm_num
    · rw [if_neg h1, if_neg h2, if_pos (by omega), if_neg (by omega)]; norm_num

/-- The weight of a position set is the type weight of its type, when the position weights
are constant on blocks. -/
theorem omega_typeOf (r : Fin L → ℕ) (rw : Fin d → ℕ) (hr : ∀ p, r p = rw (e p).1)
    (U : Finset (Fin L)) : ChargedMask.omega r U = typeWeight rw (typeOf e U) := by
  classical
  have h1 : ChargedMask.omega r U = ∑ p : Fin L, if p ∈ U then r p else 0 := by
    unfold ChargedMask.omega; rw [sum_ite_mem, univ_inter]
  rw [h1, ← e.symm.sum_comp, Fintype.sum_prod_type]
  unfold typeWeight typeOf Selector.countType
  refine sum_congr rfl fun i _ => ?_
  have h2 : ∀ a : Fin n, (if e.symm (i, a) ∈ U then r (e.symm (i, a)) else 0) =
      if a ∈ split e U i then rw i else 0 := fun a => by
    simp only [mem_split, hr, Equiv.apply_symm_apply]
  simp only [h2, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]

theorem omega_univ_typeOf (r : Fin L → ℕ) (rw : Fin d → ℕ) (hr : ∀ p, r p = rw (e p).1) :
    ChargedMask.omega r univ = typeWeight rw (fun _ => n) := by
  rw [omega_typeOf e r rw hr]
  congr 1
  funext i
  simp [typeOf, Selector.countType, split]

/-- **The split-tie weight is `x₀` of the type.** -/
theorem half_eq_x0 (r : Fin L → ℕ) (rw : Fin d → ℕ) (hr : ∀ p, r p = rw (e p).1)
    (U : Finset (Fin L)) : ChargedMask.half r U = x0 rw n (typeOf e U) := by
  unfold ChargedMask.half ChargedMask.half2 x0
  rw [omega_typeOf e r rw hr, omega_univ_typeOf e r rw hr]

/-- `x₀ ∘ typeOf` is complementary (via `complementary_typeOf`). -/
theorem complementary_x0 (rw : Fin d → ℕ) :
    ChargedMask.Complementary (fun U => x0 rw n (typeOf e U)) :=
  complementary_typeOf e _ (x0_compl rw n)

/-- Band `0` for `x₀ ∘ typeOf`: its charged sets `J` have `2ω(J) ≤ ω(univ)`. -/
theorem coeffw_x0_support (r : Fin L → ℕ) (rw : Fin d → ℕ) (hr : ∀ p, r p = rw (e p).1)
    (J : Finset (Fin L)) (h : ChargedMask.coeffw (fun U => x0 rw n (typeOf e U)) J ≠ 0) :
    2 * ChargedMask.omega r J ≤ ChargedMask.omega r univ + 0 := by
  have hx : (fun U => x0 rw n (typeOf e U)) = ChargedMask.half r :=
    funext fun U => (half_eq_x0 e r rw hr U).symm
  rw [hx] at h
  exact ChargedMask.coeffw_half_support r J h

/-- **Survivor obligation from the selector.** If the selector's mask of `x` vanishes on every
odd blockwise difference whose type fails the test `g`, then the mask of the shape weight
`x ∘ typeOf`, `ChargedMask.Pw (fun U => x (typeOf e U)) D`, vanishes on every odd position set
`D` whose type fails `g`: the obligation `Shape.surv_cancel` for `surv D := g (typeOf D)`. -/
theorem surv_cancel_of_charMask (hL : 0 < L) (x : (Fin d → ℕ) → ℚ) (g : (Fin d → ℕ) → Bool)
    (h : ∀ E : Fin d → Finset (Fin n), Odd (∑ i, (E i).card) →
      g (Selector.countType E) = false → Selector.charMask x E = 0) :
    ∀ D : Finset (Fin L), Odd D.card → g (typeOf e D) = false →
      ChargedMask.Pw (fun U => x (typeOf e U)) D = 0 := by
  intro D hD hg
  rw [Pw_typeOf e hL]
  rw [card_eq_sum e] at hD
  exact h _ hD hg

/-- The selector's cancellation at the integer heavy test (`Selector.SurvivorTest.Heavy`, which
is the rank lemma's real cutoff condition, `heavy_iff`) in the form `surv_cancel_of_charMask`
consumes, with `g = ¬Heavy`. -/
theorem cancel_of_heavy {θn θd : ℕ} (hθd : 0 < θd) (hn : 1 ≤ n) (x : (Fin d → ℕ) → ℚ)
    (h : ∀ E : Fin d → Finset (Fin n), Odd (∑ i, (E i).card) →
      ∑ i, -Real.log ((Selector.mass n (E i).card : ℝ) / 3 ^ n) / (n : ℕ) ≤
        (θn : ℝ) / θd * d * Real.log 2 → Selector.charMask x E = 0) :
    ∀ E : Fin d → Finset (Fin n), Odd (∑ i, (E i).card) →
      (!decide (Selector.SurvivorTest.Heavy θn θd n (Selector.countType E))) = false →
      Selector.charMask x E = 0 := by
  intro E hE hg
  have hH : Selector.SurvivorTest.Heavy θn θd n (Selector.countType E) := by
    simpa using hg
  have hle : ∀ i, Selector.countType E i ≤ n := fun i => by
    have := card_le_univ (E i); simpa [Selector.countType] using this
  exact h E hE ((Selector.SurvivorTest.heavy_iff θn θd n hθd hn _ hle).mp hH)

end Multiscale.SelectorSplit
