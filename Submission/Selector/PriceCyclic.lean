import Mathlib

/-!
# Cyclic growth

entropy.md, "Counting sublevels": for nonempty subsets `X, Y` of a cyclic group of order `m`,
\[ |X + Y + \{0,1\}| \ge \min(m, |X| + |Y|). \]
The proof follows the notes. Induct on `|Y|`. If some translate `Y + j` meets `X` without
being contained in it, pass to `X' = X ∪ (Y + j)`, `Y' = Y ∩ (X - j)`. Otherwise
`X + (Y - Y) ⊆ X`, so `X + Y = X + y₀`. Either translation by `1` fixes it (and then
`X = ZMod m`), or a new point `z` appears, and `z + (Y - y₀)` is a whole new block of size `|Y|`.
-/

namespace Selector

open Finset Pointwise

theorem zmod_eq_univ_of_add_one {m : ℕ} [NeZero m] (Z : Finset (ZMod m)) (hZ : Z.Nonempty)
    (h : ∀ z ∈ Z, z + 1 ∈ Z) : ∀ z, z ∈ Z := by
  obtain ⟨z₀, hz₀⟩ := hZ
  have hk : ∀ k : ℕ, z₀ + k ∈ Z := by
    intro k
    induction k with
    | zero => simpa using hz₀
    | succ k ih => have := h _ ih; push_cast; rwa [← add_assoc]
  intro z
  have := hk (z - z₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **Cyclic growth** (entropy.md, "Counting sublevels"). -/
theorem cyclic_growth {m : ℕ} [NeZero m] :
    ∀ (n : ℕ) (X Y : Finset (ZMod m)), Y.card = n → X.Nonempty → Y.Nonempty →
      min m (X.card + Y.card) ≤ (X + Y + {0, 1}).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY
  by_cases hpart : ∃ j : ZMod m, (∃ y ∈ Y, y + j ∈ X) ∧ ∃ y ∈ Y, y + j ∉ X
  · obtain ⟨j, ⟨y₁, hy₁, hy₁X⟩, ⟨y₂, hy₂, hy₂X⟩⟩ := hpart
    set Yj := Y.image (· + j)
    set X' := X ∪ Yj
    set Y' := Y.filter (fun y => y + j ∈ X)
    have hYj : Yj.card = Y.card := card_image_of_injective _ (add_left_injective j)
    have hY'img : Y'.image (· + j) = X ∩ Yj := by
      ext z
      simp only [Y', Yj, mem_image, mem_filter, mem_inter]
      constructor
      · rintro ⟨y, ⟨hy, hyX⟩, rfl⟩; exact ⟨hyX, y, hy, rfl⟩
      · rintro ⟨hzX, y, hy, rfl⟩; exact ⟨y, ⟨hy, hzX⟩, rfl⟩
    have hY'card : Y'.card = (X ∩ Yj).card := by
      rw [← hY'img, card_image_of_injective _ (add_left_injective j)]
    have hsum : X'.card + Y'.card = X.card + Y.card := by
      have := card_union_add_card_inter X Yj
      show (X ∪ Yj).card + Y'.card = X.card + Y.card
      rw [hY'card]; omega
    have hY'pos : Y'.Nonempty := ⟨y₁, mem_filter.mpr ⟨hy₁, hy₁X⟩⟩
    have hY'lt : Y'.card < n := by
      rw [← hn]
      apply card_lt_card
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact hy₂X (mem_filter.mp (h hy₂)).2
    have hsub : X' + Y' + {0, 1} ⊆ X + Y + {0, 1} := by
      intro z hz
      simp only [mem_add, mem_insert, mem_singleton] at hz ⊢
      obtain ⟨w, ⟨x, hx, y, hy, rfl⟩, e, he, rfl⟩ := hz
      obtain ⟨hy, hyX⟩ := mem_filter.mp hy
      rcases mem_union.mp hx with hx | hx
      · exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, e, he, rfl⟩
      · obtain ⟨y', hy', rfl⟩ := mem_image.mp hx
        refine ⟨(y + j) + y', ⟨y + j, hyX, y', hy', rfl⟩, e, he, ?_⟩
        ring
    have := ih _ hY'lt X' Y' rfl (hX.mono subset_union_left) hY'pos
    rw [hsum] at this
    exact this.trans (card_le_card hsub)
  · push Not at hpart
    -- `X + (Y - Y) ⊆ X`
    have hclos : ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x - y + y' ∈ X := by
      intro x hx y hy y' hy'
      have := hpart (x - y) ⟨y, hy, by simpa using hx⟩ y' hy'
      rwa [add_comm] at this
    obtain ⟨y₀, hy₀⟩ := hY
    set Z := X.image (· + y₀)
    have hZcard : Z.card = X.card := card_image_of_injective _ (add_left_injective y₀)
    have hZsub : Z ⊆ X + Y + {0, 1} := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      simp only [mem_add, mem_insert, mem_singleton]
      exact ⟨x + y₀, ⟨x, hx, y₀, hy₀, rfl⟩, 0, Or.inl rfl, add_zero _⟩
    by_cases hinv : ∀ z ∈ Z, z + 1 ∈ Z
    · have hall := zmod_eq_univ_of_add_one Z (hX.image _) hinv
      have : Z = univ := eq_univ_of_forall hall
      have hm : (univ : Finset (ZMod m)).card = m := by simp
      calc min m (X.card + Y.card) ≤ m := min_le_left _ _
        _ = Z.card := by rw [this, hm]
        _ ≤ _ := card_le_card hZsub
    · push Not at hinv
      obtain ⟨w, hw, hw1⟩ := hinv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      set z := x + y₀ + 1
      set W := Y.image (fun y => z + y - y₀)
      have hWcard : W.card = Y.card :=
        card_image_of_injective _ (fun a b h => by simpa using h)
      have hWsub : W ⊆ X + Y + {0, 1} := by
        intro u hu
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
        simp only [mem_add, mem_insert, mem_singleton]
        refine ⟨(x - y₀ + y) + y₀, ⟨x - y₀ + y, hclos x hx y₀ hy₀ y hy, y₀, hy₀, rfl⟩, 1,
          Or.inr rfl, ?_⟩
        simp only [z]; ring
      have hdisj : Disjoint Z W := by
        rw [disjoint_left]
        intro u huZ huW
        obtain ⟨x', hx', hu⟩ := mem_image.mp huZ
        obtain ⟨y, hy, rfl⟩ := mem_image.mp huW
        apply hw1
        refine mem_image.mpr ⟨x' - y + y₀, hclos x' hx' y hy y₀ hy₀, ?_⟩
        have : x' + y₀ = z + y - y₀ := hu
        simp only [z] at this ⊢
        linear_combination this
      calc min m (X.card + Y.card) ≤ X.card + Y.card := min_le_right _ _
        _ = (Z ∪ W).card := by rw [card_union_of_disjoint hdisj, hZcard, hWcard]
        _ ≤ _ := card_le_card (union_subset hZsub hWsub)

end Selector
