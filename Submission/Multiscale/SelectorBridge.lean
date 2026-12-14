import Submission.Multiscale.KeyFacts
import Submission.Multiscale.SurvivorCount
import Submission.Multiscale.SelectorSplit

set_option autoImplicit false

/-! # Shapes with selector weights

A shape whose positions are identified with the selector's blockwise coordinates by
`e : Fin L ≃ Fin d × Fin n`, with shape block `b` sent to selector block `d − 1 − b`
(`BlockRev`, reversed block order: the selector's weight `w_i` is `bits_{d−1−i}/(2β)`).

* `dtype_eq`: the shape's block type is the selector's count type, reversed.
* `heavy_dtype_iff`: the integer heavy test does not see the block order.
* `withSelector`: the shape with the type weight `x ∘ typeOf` and the survivor test
  `g ∘ typeOf`, from a complementary type weight and the selector's cancellation.
* `keyList_selector`: every realized free key's difference set is, as a blockwise set, odd and
  passes the selector's test. So the free plan runs on the selector's surviving differences, and
  the survivor count (`Multiscale.Shape.survivor_count_le`, filter `G ∘ dtype`) covers it. -/

namespace Multiscale.Shape
open Finset
open Multiscale.SelectorSplit

variable (S : Shape) {n : ℕ} (e : Fin S.L ≃ Fin S.d × Fin n)

/-- Shape block `b` is selector block `d − 1 − b`. -/
def BlockRev : Prop := ∀ p : Fin S.L, (e p).1 = Fin.rev ⟨S.blk p, S.blk_lt p⟩

variable {S e}

/-- The block type of a shape set is its selector count type, read in reversed block order. -/
theorem dtype_eq (he : S.BlockRev e) (D : Finset (Fin S.L)) (i : Fin S.d) :
    S.dtype D i = typeOf e D (Fin.rev i) := by
  unfold dtype typeOf Selector.countType
  refine card_nbij' (fun p => (e p).2) (fun a => e.symm (Fin.rev i, a)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_inter, mem_block_iff] at hp
    rw [mem_coe, mem_split]
    have h1 : (e p).1 = Fin.rev i := by rw [he p, hp.2]
    have : (Fin.rev i, (e p).2) = e p := by rw [← h1]
    rw [this, Equiv.symm_apply_apply]
    exact hp.1
  · intro a ha
    rw [mem_coe, mem_split] at ha
    rw [mem_coe, mem_inter, mem_block_iff]
    refine ⟨ha, ?_⟩
    have h := he (e.symm (Fin.rev i, a))
    rw [Equiv.apply_symm_apply] at h
    exact Fin.rev_injective h.symm
  · intro p hp
    rw [mem_coe, mem_inter, mem_block_iff] at hp
    have h1 : (e p).1 = Fin.rev i := by rw [he p, hp.2]
    have : (Fin.rev i, (e p).2) = e p := by rw [← h1]
    simp only
    rw [this, Equiv.symm_apply_apply]
  · intro a _
    simp

theorem dtype_eq_comp (he : S.BlockRev e) (D : Finset (Fin S.L)) :
    S.dtype D = typeOf e D ∘ Fin.rev :=
  funext fun i => dtype_eq he D i

/-- The heavy test is invariant under reversing the blocks. -/
theorem heavy_rev (θn θd : ℕ) (h : Fin S.d → ℕ) :
    Selector.SurvivorTest.Heavy θn θd n (h ∘ Fin.rev) ↔ Selector.SurvivorTest.Heavy θn θd n h := by
  unfold Selector.SurvivorTest.Heavy
  have : ∏ i, Selector.mass n ((h ∘ Fin.rev) i) = ∏ i, Selector.mass n (h i) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i => rfl
  rw [this]

theorem heavy_dtype_iff (he : S.BlockRev e) (θn θd : ℕ) (D : Finset (Fin S.L)) :
    Selector.SurvivorTest.Heavy θn θd n (S.dtype D) ↔
      Selector.SurvivorTest.Heavy θn θd n (typeOf e D) := by
  rw [dtype_eq_comp he, heavy_rev]

variable (S e)

/-- The shape with the selector's type weight `x ∘ typeOf`, survivor test `g ∘ typeOf`, and a
word test `ok` for the charged sets (any test true on every set with a nonzero coefficient,
e.g. the band word of `Multiscale.SelectorBand`: the RAM cannot test the coefficient). -/
def withSelector (x : (Fin S.d → ℕ) → ℚ) (g : (Fin S.d → ℕ) → Bool)
    (hx : ∀ u ∈ Selector.box S.d n, x u + x (Selector.compl n u) = 1)
    (hcancel : ∀ E : Fin S.d → Finset (Fin n), Odd (∑ i, (E i).card) →
      g (Selector.countType E) = false → Selector.charMask x E = 0)
    (ok : Finset (Fin S.L) → Bool)
    (hok : ∀ J, ChargedMask.coeffw (fun U => x (typeOf e U)) J ≠ 0 → ok J = true) : Shape where
  L := S.L
  r := S.r
  blk := S.blk
  d := S.d
  blk_lt := S.blk_lt
  p₀ := S.p₀
  x U := x (typeOf e U)
  x_compl := complementary_typeOf e x hx
  surv D := g (typeOf e D)
  surv_cancel := surv_cancel_of_charMask e (Fin.pos S.p₀) x g hcancel
  chargedOK := ok
  chargedOK_spec := hok

variable {S e}

/-- **Free keys are the selector's surviving differences.** For the shape with selector
weights, every realized key's difference set, split into blocks, has odd total size and passes
the selector's test. -/
theorem keyList_selector (x : (Fin S.d → ℕ) → ℚ) (g : (Fin S.d → ℕ) → Bool)
    (hx : ∀ u ∈ Selector.box S.d n, x u + x (Selector.compl n u) = 1)
    (hcancel : ∀ E : Fin S.d → Finset (Fin n), Odd (∑ i, (E i).card) →
      g (Selector.countType E) = false → Selector.charMask x E = 0)
    (ok : Finset (Fin S.L) → Bool)
    (hok : ∀ J, ChargedMask.coeffw (fun U => x (typeOf e U)) J ≠ 0 → ok J = true)
    (B : (S.withSelector e x g hx hcancel ok hok).Banks)
    (σ : (S.withSelector e x g hx hcancel ok hok).Key)
    (hσ : σ ∈ (S.withSelector e x g hx hcancel ok hok).keyList B) :
    Odd (∑ i, (split e σ.D i).card) ∧ g (Selector.countType (split e σ.D)) = true := by
  refine ⟨?_, mem_keyList_surv B _ hσ⟩
  have h := (keyList_valid B σ hσ).1
  have hc : σ.D.card = ∑ i, (split e σ.D i).card := card_eq_sum e σ.D
  exact hc ▸ h

end Multiscale.Shape
