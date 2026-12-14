import Mathlib

/-!
# Shift geometry (geometry.md, path bounds and eqs. (2)–(4); boost.md, matching bound)

Item E3 of `notes/selector-price-plan.md`, combinatorial core. Everything is stated in absolute
lattice coordinates: the grid is `G = [α, α + N) ⊆ ℤ` (the point `X ∈ G` is the price argument
`X / N`), the shift is `τ = T N`. For one layer and one level `0 ≤ s ≤ 1/4`:

* `L` is the low set `{Q < s}`,
* `H1 ⊇` all translates `x ± τ ∈ G` of low sites (`Q ≥ 1/2 - s`, counted by `h`),
* `H2 ⊇ H1` and contains every `τ + x - y` and `x + y - τ` in `G` for low `x, y`
  (`Q ≥ 1/2 - 2s`, counted by `g`).

These closure properties are `ShiftGeom`. With `f = |L|/N`, `h = |H1|/N`, `g = |H2|/N`:

* `ShiftGeom.half`: `2τ ≤ N → f ≤ 2h` (each site has a neighbour at distance `T`);
* `ShiftGeom.twoThirds`: `4τ ≤ N → 2f ≤ 3h` (geometry.md (1));
* `ShiftGeom.matching_one`, `ShiftGeom.matching_two`: `f ≤ h + (1 - 2T)`, and
  `f ≤ h + (4T - 1)` for `3τ ≤ N ≤ 4τ` (path matching);
* `ShiftGeom.eq2a`, `ShiftGeom.eq2b`: geometry.md (2), with `D = |a-T| + (a+2T-1)_+ + (T-a)_+`;
* `ShiftGeom.eq3`: geometry.md (3) for `b = 4`;
* `ShiftGeom.eq4`: geometry.md (4).

The proofs follow geometry.md, with all counting done through translates of intervals, the
Cauchy–Davenport bound `|X + Y| ≥ |X| + |Y| - 1` in `ℤ`, and clipping to windows. The losses
come out slightly better than in the notes (`-1/N` or `-2/N` in place of `-2/N`, `-3/N`).
-/

namespace Selector

open Finset Pointwise

/-- Closure properties of the low set `L` and the two high sets `H1 ⊆ H2` at one level. -/
structure ShiftGeom (N : ℕ) (α τ : ℤ) (L H1 H2 : Finset ℤ) : Prop where
  L_sub : ∀ x ∈ L, α ≤ x ∧ x < α + N
  H2_sub : ∀ x ∈ H2, α ≤ x ∧ x < α + N
  H12 : H1 ⊆ H2
  up : ∀ x ∈ L, x + τ < α + N → α ≤ x + τ → x + τ ∈ H1
  down : ∀ x ∈ L, α ≤ x - τ → x - τ < α + N → x - τ ∈ H1
  diff : ∀ x ∈ L, ∀ y ∈ L, α ≤ τ + x - y → τ + x - y < α + N → τ + x - y ∈ H2
  sum : ∀ x ∈ L, ∀ y ∈ L, α ≤ x + y - τ → x + y - τ < α + N → x + y - τ ∈ H2

/-! ### Counting helpers -/

/-- Clipping a set contained in `[lo, hi)` to `[p, q)` loses at most `(p-lo)_+ + (hi-q)_+`. -/
theorem card_le_card_inter_Ico_add {S : Finset ℤ} {lo hi : ℤ} (p q : ℤ)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x < hi) :
    (S.card : ℤ) ≤ (S ∩ Ico p q).card + max 0 (p - lo) + max 0 (hi - q) := by
  have hsub : S ⊆ (S ∩ Ico p q) ∪ Ico lo p ∪ Ico q hi := by
    intro x hx
    obtain ⟨h1, h2⟩ := hS x hx
    simp only [mem_union, mem_inter, mem_Ico]
    by_cases hp : p ≤ x
    · by_cases hq : x < q
      · exact Or.inl (Or.inl ⟨hx, hp, hq⟩)
      · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl (Or.inr ⟨h1, by omega⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((S ∩ Ico p q) ∪ Ico lo p) (Ico q hi)
  have h3 := card_union_le (S ∩ Ico p q) (Ico lo p)
  rw [Int.card_Ico] at h2 h3
  have e1 : (((p - lo).toNat : ℕ) : ℤ) = max 0 (p - lo) := by
    rw [Int.toNat_eq_max, max_comm]
  have e2 : (((hi - q).toNat : ℕ) : ℤ) = max 0 (hi - q) := by
    rw [Int.toNat_eq_max, max_comm]
  omega

/-- Two disjoint windows of a set. -/
theorem card_inter_add_card_inter_le (H : Finset ℤ) {u v u' v' : ℤ} (h : v ≤ u') :
    (H ∩ Ico u v).card + (H ∩ Ico u' v').card ≤ H.card := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset inter_subset_left inter_subset_left)
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_inter, mem_Ico] at hx hx'
    omega

/-- A set is covered by consecutive windows. -/
theorem card_le_card_inter_Ico_add_card_inter_Ico (S : Finset ℤ) {u v w : ℤ}
    (hS : ∀ x ∈ S, u ≤ x ∧ x < w) :
    S.card ≤ (S ∩ Ico u v).card + (S ∩ Ico v w).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨h1, h2⟩ := hS x hx
  simp only [mem_union, mem_inter, mem_Ico]
  by_cases h : x < v
  · exact Or.inl ⟨hx, h1, h⟩
  · exact Or.inr ⟨hx, by omega, h2⟩

theorem card_inter_Ico_split (S : Finset ℤ) {u v w : ℤ} (huv : u ≤ v) (hvw : v ≤ w) :
    (S ∩ Ico u w).card = (S ∩ Ico u v).card + (S ∩ Ico v w).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico huv hvw, inter_union_distrib_left,
    card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  simp only [mem_inter, mem_Ico] at hx hx'
  omega

theorem card_eq_inter_Ico {S : Finset ℤ} {u w : ℤ} (hS : ∀ x ∈ S, u ≤ x ∧ x < w) :
    S.card = (S ∩ Ico u w).card := by
  congr 1
  ext x
  simp only [mem_inter, mem_Ico]
  exact ⟨fun hx => ⟨hx, hS x hx⟩, fun hx => hx.1⟩

/-- Four windows `[u1,u2), [u2,u3), [u3,u4), [u5,u6)` with `u4 ≤ u5`. -/
theorem card_le_of_four_windows (H : Finset ℤ) {u1 u2 u3 u4 u5 u6 : ℤ} (h12 : u1 ≤ u2)
    (h23 : u2 ≤ u3) (h34 : u3 ≤ u4) (h45 : u4 ≤ u5) :
    (H ∩ Ico u1 u2).card + (H ∩ Ico u2 u3).card + (H ∩ Ico u3 u4).card + (H ∩ Ico u5 u6).card
      ≤ H.card := by
  have a := card_inter_Ico_split H h12 h23
  have b := card_inter_Ico_split H (h12.trans h23) h34
  have c := card_inter_add_card_inter_le H (u := u1) (v := u4) (u' := u5) (v' := u6) h45
  omega

theorem card_inter_Ico_le (S : Finset ℤ) (u v : ℤ) : ((S ∩ Ico u v).card : ℤ) ≤ max 0 (v - u) := by
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico u v))
  rw [Int.card_Ico] at this
  have e : (((v - u).toNat : ℕ) : ℤ) = max 0 (v - u) := by rw [Int.toNat_eq_max, max_comm]
  omega

/-- Cauchy–Davenport in `ℤ`. -/
theorem card_add_ge {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card + Y.card ≤ (X + Y).card + 1 := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hX hY
  have h1 : 1 ≤ X.card := hX.card_pos
  omega

/-- **Sumset with clipping.** If every `x + y + κ` (`x ∈ X`, `y ∈ Y`) lies in `[lo, hi)` and
belongs to `H` whenever it lies in `[p, q)`, then `|X| + |Y| ≤ |H ∩ [p,q)| + 1 + (p-lo)_+ +
(hi-q)_+`. -/
theorem card_sum_clip (H : Finset ℤ) {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty)
    {κ lo hi p q : ℤ} (hrange : ∀ x ∈ X, ∀ y ∈ Y, lo ≤ x + y + κ ∧ x + y + κ < hi)
    (hmem : ∀ x ∈ X, ∀ y ∈ Y, p ≤ x + y + κ → x + y + κ < q → x + y + κ ∈ H) :
    (X.card + Y.card : ℤ) ≤ (H ∩ Ico p q).card + 1 + max 0 (p - lo) + max 0 (hi - q) := by
  set S := (X + Y).image (· + κ) with hSdef
  have hS : S.card = (X + Y).card := card_image_of_injective _ (add_left_injective κ)
  have cd := card_add_ge hX hY
  have hmemS : ∀ z ∈ S, ∃ x ∈ X, ∃ y ∈ Y, z = x + y + κ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
    exact ⟨x, hx, y, hy, rfl⟩
  have hSr : ∀ z ∈ S, lo ≤ z ∧ z < hi := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hmemS z hz
    exact hrange x hx y hy
  have clip := card_le_card_inter_Ico_add p q hSr
  have sub : S ∩ Ico p q ⊆ H ∩ Ico p q := by
    intro z hz
    rw [mem_inter, mem_Ico] at hz ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := hmemS z hz.1
    exact ⟨hmem x hx y hy hz.2.1 hz.2.2, hz.2⟩
  have := card_le_card sub
  omega

variable {N : ℕ} {α τ : ℤ} {L H1 H2 : Finset ℤ}

namespace ShiftGeom

/-! ### Translates of windows -/

/-- Low sites in `[u, v)` move up by `τ` into `H1`. -/
theorem card_up (h : ShiftGeom N α τ L H1 H2) {u v : ℤ} (hu : α ≤ u + τ) (hv : v + τ ≤ α + N) :
    (L ∩ Ico u v).card ≤ (H1 ∩ Ico (u + τ) (v + τ)).card := by
  refine card_le_card_of_injOn (· + τ) ?_ ?_
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Ico, Set.mem_Ico] at hx ⊢
    refine ⟨h.up x hx.1 (by omega) (by omega), by omega, by omega⟩
  · intro x _ y _ hxy
    simpa using hxy

/-- Low sites in `[u, v)` move down by `τ` into `H1`. -/
theorem card_down (h : ShiftGeom N α τ L H1 H2) {u v : ℤ} (hu : α ≤ u - τ) (hv : v - τ ≤ α + N) :
    (L ∩ Ico u v).card ≤ (H1 ∩ Ico (u - τ) (v - τ)).card := by
  refine card_le_card_of_injOn (· - τ) ?_ ?_
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Ico, Set.mem_Ico] at hx ⊢
    refine ⟨h.down x hx.1 (by omega) (by omega), by omega, by omega⟩
  · intro x _ y _ hxy
    simpa using hxy

/-- **Pairing.** If `[u, v)` and `[u+τ, v+τ)` are disjoint windows of `G`, the low sites in
their union are at most the `H1` sites there. -/
theorem card_pair (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) {u v : ℤ} (hu : α ≤ u) (_huv : v ≤ u + τ)
    (hv : v + τ ≤ α + N) :
    (L ∩ Ico u v).card + (L ∩ Ico (u + τ) (v + τ)).card ≤
      (H1 ∩ Ico u v).card + (H1 ∩ Ico (u + τ) (v + τ)).card := by
  have h1 := h.card_up (u := u) (v := v) (by omega) hv
  have h2 := h.card_down (u := u + τ) (v := v + τ) (by omega) (by omega)
  simp only [add_sub_cancel_right] at h2
  omega

theorem card_pair_le (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) {u v : ℤ} (hu : α ≤ u)
    (huv : v ≤ u + τ) (hv : v + τ ≤ α + N) :
    (L ∩ Ico u v).card + (L ∩ Ico (u + τ) (v + τ)).card ≤ H1.card := by
  have := h.card_pair hτ hu huv hv
  have := card_inter_add_card_inter_le H1 (u := u) (v := v) (u' := u + τ) (v' := v + τ) huv
  omega

theorem card_H1_le_H2 (h : ShiftGeom N α τ L H1 H2) : H1.card ≤ H2.card := card_le_card h.H12

/-! ### Path bounds -/

/-- **`h ≥ f/2`** when `T ≤ 1/2`: every site has a neighbour at distance `T`. -/
theorem half (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h2 : 2 * τ ≤ N) :
    L.card ≤ 2 * H1.card := by
  have hcov := card_le_card_inter_Ico_add_card_inter_Ico L (u := α) (v := α + N - τ)
    (w := α + N) h.L_sub
  have hup := h.card_up (u := α) (v := α + N - τ) (by omega) (by omega)
  have hdn := h.card_down (u := α + N - τ) (v := α + N) (by omega) (by omega)
  have c1 := card_le_card (inter_subset_left (s₁ := H1) (s₂ := Ico (α + τ) (α + N - τ + τ)))
  have c2 := card_le_card (inter_subset_left (s₁ := H1) (s₂ := Ico (α + N - τ - τ) (α + N - τ)))
  omega

/-- **geometry.md (1)**, `h ≥ 2f/3` when `T ≤ 1/4`. Write `a₁, a₃` for the low sites in the
first and last portions of length `T`. Then `h ≥ f - a₃`, `h ≥ f - a₁` (translate the rest
inwards) and `h ≥ a₁ + a₃` (the two inward translates are disjoint since `4T ≤ 1`). -/
theorem twoThirds (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h4 : 4 * τ ≤ N) :
    2 * L.card ≤ 3 * H1.card := by
  have hcov1 := card_le_card_inter_Ico_add_card_inter_Ico L (u := α) (v := α + N - τ)
    (w := α + N) h.L_sub
  have hcov2 := card_le_card_inter_Ico_add_card_inter_Ico L (u := α) (v := α + τ)
    (w := α + N) h.L_sub
  have hup := h.card_up (u := α) (v := α + N - τ) (by omega) (by omega)
  have hdn := h.card_down (u := α + τ) (v := α + N) (by omega) (by omega)
  have c1 := card_le_card (inter_subset_left (s₁ := H1) (s₂ := Ico (α + τ) (α + N - τ + τ)))
  have c2 := card_le_card (inter_subset_left (s₁ := H1) (s₂ := Ico (α + τ - τ) (α + N - τ)))
  have ha1 := h.card_up (u := α) (v := α + τ) (by omega) (by omega)
  have ha3 := h.card_down (u := α + N - τ) (v := α + N) (by omega) (by omega)
  have hdisj := card_inter_add_card_inter_le H1 (u := α + τ) (v := α + τ + τ)
    (u' := α + N - τ - τ) (v' := α + N - τ) (by omega)
  omega

/-- **Matching, `T ≤ 1/2`**: pair `[a, a+T)` with `[a+T, a+2T)`; at most `1 - 2T` sites are
unmatched, so `f ≤ h + (1 - 2T)`. -/
theorem matching_one (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h2 : 2 * τ ≤ N) :
    (L.card : ℤ) ≤ H1.card + (N - 2 * τ) := by
  have hL := card_eq_inter_Ico h.L_sub
  have s1 := card_inter_Ico_split L (u := α) (v := α + τ) (w := α + N) (by omega) (by omega)
  have s2 := card_inter_Ico_split L (u := α + τ) (v := α + τ + τ) (w := α + N) (by omega)
    (by omega)
  have hp := h.card_pair_le hτ (u := α) (v := α + τ) le_rfl le_rfl (by omega)
  have hrest := card_inter_Ico_le L (α + τ + τ) (α + N)
  have : max 0 (α + N - (α + τ + τ)) = (N : ℤ) - 2 * τ := by
    rw [max_eq_right (by omega)]; ring
  omega

/-- **Matching, `1/4 ≤ T ≤ 1/3`**: pair `[a, a+T)` with `[a+T, a+2T)` and `[a+2T, a+1-T)` with
`[a+3T, a+1)`; the unmatched sites `[a+1-T, a+3T)` number `4T - 1`, so `f ≤ h + (4T - 1)`. -/
theorem matching_two (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h3 : 3 * τ ≤ N)
    (h4 : N ≤ 4 * τ) :
    (L.card : ℤ) ≤ H1.card + (4 * τ - N) := by
  have hL := card_eq_inter_Ico h.L_sub
  have s1 := card_inter_Ico_split L (u := α) (v := α + τ) (w := α + N) (by omega) (by omega)
  have s2 := card_inter_Ico_split L (u := α + τ) (v := α + τ + τ) (w := α + N) (by omega)
    (by omega)
  have s3 := card_inter_Ico_split L (u := α + τ + τ) (v := α + N - τ) (w := α + N) (by omega)
    (by omega)
  have s4 := card_inter_Ico_split L (u := α + N - τ) (v := α + τ + τ + τ) (w := α + N)
    (by omega) (by omega)
  have hunm := card_inter_Ico_le L (α + N - τ) (α + τ + τ + τ)
  have hm : max 0 (α + τ + τ + τ - (α + N - τ)) = 4 * τ - N := by
    rw [max_eq_right (by omega)]; ring
  -- the two pairings and the disjointness of their `H1` windows
  have p1 := h.card_pair hτ (u := α) (v := α + τ) le_rfl le_rfl (by omega)
  have p2 := h.card_pair hτ (u := α + τ + τ) (v := α + N - τ) (by omega) (by omega) (by omega)
  have hH := card_le_of_four_windows H1 (u1 := α) (u2 := α + τ) (u3 := α + τ + τ)
    (u4 := α + N - τ) (u5 := α + τ + τ + τ) (u6 := α + N - τ + τ) (by omega) (by omega)
    (by omega) (by omega)
  have e6 : (α : ℤ) + N - τ + τ = α + N := by ring
  rw [e6] at p2 hH
  omega

/-! ### The two end intervals (geometry.md (2)) -/

/-- The loss `D = |a-T| + (a+2T-1)_+ + (T-a)_+` of geometry.md (2), in lattice units. -/
def geoD (N : ℕ) (α τ : ℤ) : ℤ := |α - τ| + max 0 (α + 2 * τ - N) + max 0 (τ - α)

/-- The `h` count in geometry.md (2): with `A, B, C` the low sites in the first `T`, middle
`1 - 2T` and last `T` portions, `h ≥ 2β + α' - o₁` and `h ≥ 2β + χ - o₂`, where the overlaps
satisfy `o₁ + o₂ ≤ β` and `o₁, o₂ ≤ (1 - 3T)_+`. -/
theorem eq2_h (h : ShiftGeom N α τ L H1 H2) (_hτ : 0 ≤ τ) (h2 : 2 * τ ≤ N) (h4 : N ≤ 4 * τ) :
    ∃ o1 o2 : ℕ, o1 + o2 ≤ (L ∩ Ico (α + τ) (α + N - τ)).card ∧
      (o1 : ℤ) ≤ max 0 (N - 3 * τ) ∧ (o2 : ℤ) ≤ max 0 (N - 3 * τ) ∧
      2 * (L ∩ Ico (α + τ) (α + N - τ)).card + (L ∩ Ico α (α + τ)).card ≤ H1.card + o1 ∧
      2 * (L ∩ Ico (α + τ) (α + N - τ)).card + (L ∩ Ico (α + N - τ) (α + N)).card ≤
        H1.card + o2 := by
  set A := L ∩ Ico α (α + τ)
  set B := L ∩ Ico (α + τ) (α + N - τ)
  set C := L ∩ Ico (α + N - τ) (α + N)
  set Bm := B.image (· - τ)
  set Bp := B.image (· + τ)
  set Ap := A.image (· + τ)
  set Cm := C.image (· - τ)
  have cBm : Bm.card = B.card := card_image_of_injective _ (sub_left_injective)
  have cBp : Bp.card = B.card := card_image_of_injective _ (add_left_injective τ)
  have cAp : Ap.card = A.card := card_image_of_injective _ (add_left_injective τ)
  have cCm : Cm.card = C.card := card_image_of_injective _ (sub_left_injective)
  have mB : ∀ z ∈ Bm, α ≤ z ∧ z < α + N - 2 * τ ∧ z ∈ H1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := hx
    simp only [B, mem_inter, mem_Ico] at hx'
    exact ⟨by omega, by omega, h.down x hx'.1 (by omega) (by omega)⟩
  have pB : ∀ z ∈ Bp, α + 2 * τ ≤ z ∧ z < α + N ∧ z ∈ H1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := hx
    simp only [B, mem_inter, mem_Ico] at hx'
    exact ⟨by omega, by omega, h.up x hx'.1 (by omega) (by omega)⟩
  have pA : ∀ z ∈ Ap, α + τ ≤ z ∧ z < α + 2 * τ ∧ z ∈ H1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := hx
    simp only [A, mem_inter, mem_Ico] at hx'
    exact ⟨by omega, by omega, h.up x hx'.1 (by omega) (by omega)⟩
  have mC : ∀ z ∈ Cm, α + N - 2 * τ ≤ z ∧ z < α + N - τ ∧ z ∈ H1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := hx
    simp only [C, mem_inter, mem_Ico] at hx'
    exact ⟨by omega, by omega, h.down x hx'.1 (by omega) (by omega)⟩
  refine ⟨(Bm ∩ Ap).card, (Bp ∩ Cm).card, ?_, ?_, ?_, ?_, ?_⟩
  · -- the two overlaps come from disjoint parts of `B`
    have s1 : Bm ∩ Ap ⊆ (B ∩ Ico (α + 2 * τ) (α + 3 * τ)).image (· - τ) := by
      intro z hz
      rw [mem_inter] at hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz.1
      have := pA _ hz.2
      exact mem_image.mpr ⟨x, mem_inter.mpr ⟨hx, mem_Ico.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    have s2 : Bp ∩ Cm ⊆ (B ∩ Ico (α + N - 3 * τ) (α + N - 2 * τ)).image (· + τ) := by
      intro z hz
      rw [mem_inter] at hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz.1
      have := mC _ hz.2
      exact mem_image.mpr ⟨x, mem_inter.mpr ⟨hx, mem_Ico.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    have k1 := (card_le_card s1).trans card_image_le
    have k2 := (card_le_card s2).trans card_image_le
    have k3 := card_inter_add_card_inter_le B (u := α + N - 3 * τ) (v := α + N - 2 * τ)
      (u' := α + 2 * τ) (v' := α + 3 * τ) (by omega)
    omega
  · have s1 : Bm ∩ Ap ⊆ Ico (α + τ) (α + N - 2 * τ) := by
      intro z hz
      rw [mem_inter] at hz
      have := mB _ hz.1
      have := pA _ hz.2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have := card_le_card s1
    rw [Int.card_Ico] at this
    have e : (((α + N - 2 * τ - (α + τ)).toNat : ℕ) : ℤ) = max 0 (N - 3 * τ) := by
      rw [Int.toNat_eq_max, max_comm]; congr 1; ring
    omega
  · have s1 : Bp ∩ Cm ⊆ Ico (α + 2 * τ) (α + N - τ) := by
      intro z hz
      rw [mem_inter] at hz
      have := pB _ hz.1
      have := mC _ hz.2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have := card_le_card s1
    rw [Int.card_Ico] at this
    have e : (((α + N - τ - (α + 2 * τ)).toNat : ℕ) : ℤ) = max 0 (N - 3 * τ) := by
      rw [Int.toNat_eq_max, max_comm]; congr 1; ring
    omega
  · have hd : Disjoint (Bm ∪ Ap) Bp := by
      rw [disjoint_left]
      intro z hz hz'
      have := pB _ hz'
      rcases mem_union.mp hz with hz | hz
      · have := mB _ hz; omega
      · have := pA _ hz; omega
    have hsub : Bm ∪ Ap ∪ Bp ⊆ H1 := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · rcases mem_union.mp hz with hz | hz
        · exact (mB _ hz).2.2
        · exact (pA _ hz).2.2
      · exact (pB _ hz).2.2
    have := card_le_card hsub
    rw [card_union_of_disjoint hd] at this
    have := card_union_add_card_inter Bm Ap
    omega
  · have hd : Disjoint Bm (Bp ∪ Cm) := by
      rw [disjoint_left]
      intro z hz hz'
      have := mB _ hz
      rcases mem_union.mp hz' with hz' | hz'
      · have := pB _ hz'; omega
      · have := mC _ hz'; omega
    have hsub : Bm ∪ (Bp ∪ Cm) ⊆ H1 := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact (mB _ hz).2.2
      · rcases mem_union.mp hz with hz | hz
        · exact (pB _ hz).2.2
        · exact (mC _ hz).2.2
    have := card_le_card hsub
    rw [card_union_of_disjoint hd] at this
    have := card_union_add_card_inter Bp Cm
    omega

/-- The `g` count in geometry.md (2), both end sets nonempty: `T + (A-A)_{≥0}` (or the same with
`C`) clipped to the first portion, and `T + C - A` clipped to the rest. -/
theorem eq2_g (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h2 : 2 * τ ≤ N)
    (hA : (L ∩ Ico α (α + τ)).Nonempty) (hC : (L ∩ Ico (α + N - τ) (α + N)).Nonempty) :
    (max (L ∩ Ico α (α + τ)).card (L ∩ Ico (α + N - τ) (α + N)).card : ℤ) +
        (L ∩ Ico α (α + τ)).card + (L ∩ Ico (α + N - τ) (α + N)).card ≤
      H2.card + geoD N α τ + 1 := by
  set A := L ∩ Ico α (α + τ)
  set C := L ∩ Ico (α + N - τ) (α + N)
  have hAL : ∀ x ∈ A, x ∈ L ∧ α ≤ x ∧ x < α + τ := fun x hx => by
    simp only [A, mem_inter, mem_Ico] at hx; exact ⟨hx.1, hx.2⟩
  have hCL : ∀ x ∈ C, x ∈ L ∧ α + N - τ ≤ x ∧ x < α + N := fun x hx => by
    simp only [C, mem_inter, mem_Ico] at hx; exact ⟨hx.1, hx.2⟩
  -- first portion: `T + (X - min X)` for `X = A` or `X = C`
  have first : ∀ (X : Finset ℤ) (hX : X.Nonempty) (c : ℤ), (∀ x ∈ X, x ∈ L ∧ c ≤ x ∧ x < c + τ) →
      (X.card : ℤ) ≤ (H2 ∩ Ico α (α + τ)).card + max 0 (α - τ) + max 0 (τ - α) := by
    intro X hX c hXc
    have hm := X.min'_mem hX
    have hm' := hXc _ hm
    have key := card_sum_clip H2 hX (singleton_nonempty (-(X.min' hX))) (κ := τ) (lo := τ)
      (hi := 2 * τ) (p := α) (q := α + τ) (by
        intro x hx y hy
        rw [mem_singleton] at hy
        subst hy
        have := X.min'_le x hx
        have := hXc x hx
        constructor <;> omega) (by
        intro x hx y hy h1 h2'
        rw [mem_singleton] at hy
        subst hy
        have := h.diff x (hXc x hx).1 _ hm'.1 (by omega) (by omega)
        convert this using 1; ring)
    rw [card_singleton] at key
    have e : max 0 (2 * τ - (α + τ)) = max 0 (τ - α) := by congr 1; ring
    omega
  have f1 := first A hA α (fun x hx => hAL x hx)
  have f2 := first C hC (α + N - τ) (fun x hx => by
    have := hCL x hx; exact ⟨this.1, this.2.1, by omega⟩)
  -- the rest: `T + C - A`
  have hnA : (-A).Nonempty := hA.neg
  have key := card_sum_clip H2 hC hnA (κ := τ) (lo := N - τ + 1) (hi := N + τ) (p := α + τ)
    (q := α + N) (by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_neg.mp hy
      have := hCL x hx; have := hAL a ha
      constructor <;> omega) (by
      intro x hx y hy h1 h2'
      obtain ⟨a, ha, rfl⟩ := mem_neg.mp hy
      have := h.diff x (hCL x hx).1 a (hAL a ha).1 (by omega) (by omega)
      convert this using 1; ring)
  rw [card_neg] at key
  have e1 : max 0 (α + τ - (N - τ + 1)) ≤ max 0 (α + 2 * τ - N) := max_le_max le_rfl (by omega)
  have e2 : max 0 (N + τ - (α + N)) = max 0 (τ - α) := by congr 1; ring
  have dis := card_inter_add_card_inter_le H2 (u := α) (v := α + τ) (u' := α + τ) (v' := α + N)
    le_rfl
  have habs : |α - τ| = max 0 (α - τ) + max 0 (τ - α) := by
    rcases le_total α τ with hle | hle
    · rw [abs_of_nonpos (by omega), max_eq_left (by omega), max_eq_right (by omega)]; ring
    · rw [abs_of_nonneg (by omega), max_eq_right (by omega), max_eq_left (by omega)]; ring
  unfold geoD
  rcases le_total A.card C.card with hle | hle
  · rw [max_eq_right (by exact_mod_cast hle)]; omega
  · rw [max_eq_left (by exact_mod_cast hle)]; omega

/-- **geometry.md (2), first line** (`1/4 ≤ T ≤ 1/3`):
`g + (3/2) h ≥ (9/4) f - D - 1/N`, in lattice units. -/
theorem eq2a (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h3 : 3 * τ ≤ N) (h4 : N ≤ 4 * τ) :
    9 * (L.card : ℤ) ≤ 4 * H2.card + 6 * H1.card + 4 * geoD N α τ + 4 := by
  obtain ⟨o1, o2, ho, _, _, hh1, hh2⟩ := h.eq2_h hτ (by omega) h4
  have hL := card_eq_inter_Ico h.L_sub
  have s1 := card_inter_Ico_split L (u := α) (v := α + τ) (w := α + N) (by omega) (by omega)
  have s2 := card_inter_Ico_split L (u := α + τ) (v := α + N - τ) (w := α + N) (by omega)
    (by omega)
  have h12 := h.card_H1_le_H2
  have hD : 0 ≤ geoD N α τ := by unfold geoD; positivity
  by_cases hA : (L ∩ Ico α (α + τ)).Nonempty
  · by_cases hC : (L ∩ Ico (α + N - τ) (α + N)).Nonempty
    · have g := h.eq2_g hτ (by omega) hA hC
      have m1 := le_max_left ((L ∩ Ico α (α + τ)).card : ℤ) (L ∩ Ico (α + N - τ) (α + N)).card
      have m2 := le_max_right ((L ∩ Ico α (α + τ)).card : ℤ) (L ∩ Ico (α + N - τ) (α + N)).card
      push_cast at g m1 m2
      omega
    · rw [not_nonempty_iff_eq_empty] at hC
      rw [hC, card_empty] at s2 hh2
      omega
  · rw [not_nonempty_iff_eq_empty] at hA
    rw [hA, card_empty] at s1 hh1
    omega

/-- **geometry.md (2), second line** (`1/4 ≤ T ≤ 1/2`):
`g + h ≥ 2f - D - (1-3T)_+ - 1/N`, in lattice units. -/
theorem eq2b (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h2 : 2 * τ ≤ N) (h4 : N ≤ 4 * τ) :
    4 * (L.card : ℤ) ≤ 2 * H2.card + 2 * H1.card + 2 * geoD N α τ + 2 * max 0 (N - 3 * τ) + 2 := by
  obtain ⟨o1, o2, ho, ho1, ho2, hh1, hh2⟩ := h.eq2_h hτ h2 h4
  have hL := card_eq_inter_Ico h.L_sub
  have s1 := card_inter_Ico_split L (u := α) (v := α + τ) (w := α + N) (by omega) (by omega)
  have s2 := card_inter_Ico_split L (u := α + τ) (v := α + N - τ) (w := α + N) (by omega)
    (by omega)
  have h12 := h.card_H1_le_H2
  have hD : 0 ≤ geoD N α τ := by unfold geoD; positivity
  have hM : 0 ≤ max 0 ((N : ℤ) - 3 * τ) := le_max_left _ _
  by_cases hA : (L ∩ Ico α (α + τ)).Nonempty
  · by_cases hC : (L ∩ Ico (α + N - τ) (α + N)).Nonempty
    · have g := h.eq2_g hτ h2 hA hC
      have m1 := le_max_left ((L ∩ Ico α (α + τ)).card : ℤ) (L ∩ Ico (α + N - τ) (α + N)).card
      have m2 := le_max_right ((L ∩ Ico α (α + τ)).card : ℤ) (L ∩ Ico (α + N - τ) (α + N)).card
      push_cast at g m1 m2
      omega
    · rw [not_nonempty_iff_eq_empty] at hC
      rw [hC, card_empty] at s2 hh2
      omega
  · rw [not_nonempty_iff_eq_empty] at hA
    rw [hA, card_empty] at s1 hh1
    omega

/-! ### Three-vertex paths (geometry.md (3), `b = 4`) -/

/-- **geometry.md (3)** with `b = 4` (`1/3 ≤ T ≤ 1/2`, `N = 2M`):
`g + 4h ≥ 4f - 2(T-a)_+ - 2(a + 3/2 - 5T)_+ - 2/N`, in lattice units. -/
theorem eq3 (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) {M : ℤ} (hM : (N : ℤ) = 2 * M)
    (h2 : 2 * τ ≤ N) (h3 : N ≤ 3 * τ) :
    4 * (L.card : ℤ) ≤ H2.card + 4 * H1.card + 2 * max 0 (τ - α) +
      2 * max 0 (α + 3 * M - 5 * τ) + 2 := by
  set r : ℤ := N - 2 * τ with hr
  set U := L ∩ Ico α (α + r) with hUdef
  set V := L ∩ Ico (α + 2 * τ) (α + N) with hVdef
  have hL := card_eq_inter_Ico h.L_sub
  -- `|U|, |V| ≥ f - h`: discard the first (last) vertices, match the rest
  have sU := card_inter_Ico_split L (u := α) (v := α + r) (w := α + N) (by omega) (by omega)
  have sU2 := card_inter_Ico_split L (u := α + r) (v := α + r + τ) (w := α + N) (by omega)
    (by omega)
  have pU := h.card_pair_le hτ (u := α + r) (v := α + r + τ) (by omega) le_rfl (by omega)
  have eU : α + r + τ + τ = α + N := by omega
  rw [eU] at pU
  have sV := card_inter_Ico_split L (u := α) (v := α + 2 * τ) (w := α + N) (by omega) (by omega)
  have sV2 := card_inter_Ico_split L (u := α) (v := α + τ) (w := α + 2 * τ) (by omega) (by omega)
  have pV := h.card_pair_le hτ (u := α) (v := α + τ) le_rfl le_rfl (by omega)
  have eV : α + τ + τ = α + 2 * τ := by ring
  rw [eV] at pV
  rw [← hUdef] at sU
  rw [← hVdef] at sV
  have hUL : ∀ x ∈ U, x ∈ L ∧ α ≤ x ∧ x < α + r := fun x hx => by
    simp only [U, mem_inter, mem_Ico] at hx; exact ⟨hx.1, hx.2⟩
  have hVL : ∀ x ∈ V, x ∈ L ∧ α + 2 * τ ≤ x ∧ x < α + N := fun x hx => by
    simp only [V, mem_inter, mem_Ico] at hx; exact ⟨hx.1, hx.2⟩
  have m0 : 0 ≤ max 0 (τ - α) := le_max_left _ _
  have m1 : 0 ≤ max 0 (α + 3 * M - 5 * τ) := le_max_left _ _
  by_cases hfh : L.card ≤ H1.card
  · have : (L.card : ℤ) ≤ H1.card := by exact_mod_cast hfh
    have : (0 : ℤ) ≤ H2.card := by positivity
    omega
  push Not at hfh
  have hUne : U.Nonempty := by
    by_contra hU
    rw [not_nonempty_iff_eq_empty] at hU
    have : U.card = 0 := by rw [hU, card_empty]
    omega
  have hVne : V.Nonempty := by
    by_contra hV
    rw [not_nonempty_iff_eq_empty] at hV
    have : V.card = 0 := by rw [hV, card_empty]
    omega
  -- `U + U - T`, clipped to the left half
  have kA := card_sum_clip H2 hUne hUne (κ := -τ) (lo := 2 * α - τ) (hi := 2 * α + 2 * r - τ - 1)
    (p := α) (q := α + M) (by
      intro x hx y hy
      have := hUL x hx; have := hUL y hy
      constructor <;> omega) (by
      intro x hx y hy h1 h2'
      have := h.sum x (hUL x hx).1 y (hUL y hy).1 (by omega) (by omega)
      convert this using 1; ring)
  -- `T + V - U`, clipped to the right half
  have hnU : (-U).Nonempty := hUne.neg
  have kB := card_sum_clip H2 hVne hnU (κ := τ) (lo := 5 * τ - N + 1) (hi := N + τ)
    (p := α + M) (q := α + N) (by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_neg.mp hy
      have := hVL x hx; have := hUL u hu
      constructor <;> omega) (by
      intro x hx y hy h1 h2'
      obtain ⟨u, hu, rfl⟩ := mem_neg.mp hy
      have := h.diff x (hVL x hx).1 u (hUL u hu).1 (by omega) (by omega)
      convert this using 1; ring)
  rw [card_neg] at kB
  have l1 : max 0 (α - (2 * α - τ)) = max 0 (τ - α) := by congr 1; ring
  have l2 : max 0 (2 * α + 2 * r - τ - 1 - (α + M)) ≤ max 0 (α + 3 * M - 5 * τ) :=
    max_le_max le_rfl (by omega)
  have l3 : max 0 (α + M - (5 * τ - N + 1)) ≤ max 0 (α + 3 * M - 5 * τ) :=
    max_le_max le_rfl (by omega)
  have l4 : max 0 (N + τ - (α + N)) = max 0 (τ - α) := by congr 1; ring
  have dis := card_inter_add_card_inter_le H2 (u := α) (v := α + M) (u' := α + M) (v' := α + N)
    le_rfl
  omega

/-! ### Long shifts (geometry.md (4)) -/

/-- **geometry.md (4)** (`1/2 ≤ T ≤ (1+a)/2`): `g + 3h ≥ 3f - 2(a+T-1)_+ - 2/N`, in lattice
units. -/
theorem eq4 (h : ShiftGeom N α τ L H1 H2) (hτ : 0 ≤ τ) (h2 : N ≤ 2 * τ) (h2' : 2 * τ ≤ N + α)
    (hα : 2 * α ≤ N) :
    3 * (L.card : ℤ) ≤ H2.card + 3 * H1.card + 2 * max 0 (α + τ - N) + 2 := by
  set U := L ∩ Ico (α + N - τ) (α + τ) with hUdef
  have hL := card_eq_inter_Ico h.L_sub
  have s1 := card_inter_Ico_split L (u := α) (v := α + N - τ) (w := α + N) (by omega) (by omega)
  have s2 := card_inter_Ico_split L (u := α + N - τ) (v := α + τ) (w := α + N) (by omega)
    (by omega)
  have pr := h.card_pair_le hτ (u := α) (v := α + N - τ) le_rfl (by omega) (by omega)
  have e1 : α + N - τ + τ = α + N := by ring
  have e2 : α + τ = α + τ := rfl
  rw [e1] at pr
  rw [← hUdef] at s2
  have hUL : ∀ x ∈ U, x ∈ L ∧ α + N - τ ≤ x ∧ x < α + τ := fun x hx => by
    simp only [U, mem_inter, mem_Ico] at hx; exact ⟨hx.1, hx.2⟩
  have m0 : 0 ≤ max 0 (α + τ - N) := le_max_left _ _
  by_cases hfh : L.card ≤ H1.card
  · have : (L.card : ℤ) ≤ H1.card := by exact_mod_cast hfh
    have : (0 : ℤ) ≤ H2.card := by positivity
    omega
  push Not at hfh
  have hUne : U.Nonempty := by
    by_contra hU
    rw [not_nonempty_iff_eq_empty] at hU
    have : U.card = 0 := by rw [hU, card_empty]
    omega
  set m := U.min' hUne
  have hm := hUL m (U.min'_mem hUne)
  -- `T - (U - U)_{>0}`, clipped to `[a, T)`
  have kA : (U.card : ℤ) - 1 ≤ (H2 ∩ Ico α τ).card + max 0 (α + τ - N) := by
    by_cases hU2 : (U.erase m).Nonempty
    · have hn : (-(U.erase m)).Nonempty := hU2.neg
      have k := card_sum_clip H2 (singleton_nonempty m) hn (κ := τ) (lo := N - τ + 1) (hi := τ)
        (p := α) (q := τ) (by
          intro x hx y hy
          rw [mem_singleton] at hx
          subst hx
          obtain ⟨u, hu, rfl⟩ := mem_neg.mp hy
          have hu' := mem_erase.mp hu
          have := U.min'_le u hu'.2
          have := hUL u hu'.2
          have : u ≠ U.min' hUne := hu'.1
          constructor <;> omega) (by
          intro x hx y hy h1 h2''
          rw [mem_singleton] at hx
          subst hx
          obtain ⟨u, hu, rfl⟩ := mem_neg.mp hy
          have hu' := mem_erase.mp hu
          have := h.diff _ hm.1 u (hUL u hu'.2).1 (by omega) (by omega)
          convert this using 1; ring)
      rw [card_neg, card_singleton, card_erase_of_mem (U.min'_mem hUne)] at k
      have hpos : 1 ≤ U.card := card_pos.mpr hUne
      have l1 : max 0 (α - (N - τ + 1)) ≤ max 0 (α + τ - N) := max_le_max le_rfl (by omega)
      have l2 : max 0 (τ - τ) = 0 := by simp
      push_cast [Nat.cast_sub hpos] at k
      omega
    · rw [not_nonempty_iff_eq_empty] at hU2
      have := card_erase_of_mem (U.min'_mem hUne)
      rw [hU2, card_empty] at this
      have : (0 : ℤ) ≤ (H2 ∩ Ico α τ).card := by positivity
      omega
  -- `U + U - T`, clipped to `[T, a + 1)`
  have kB := card_sum_clip H2 hUne hUne (κ := -τ) (lo := 2 * α + 2 * N - 3 * τ)
    (hi := 2 * α + τ - 1) (p := τ) (q := α + N) (by
      intro x hx y hy
      have := hUL x hx; have := hUL y hy
      constructor <;> omega) (by
      intro x hx y hy h1 h2''
      have := h.sum x (hUL x hx).1 y (hUL y hy).1 (by omega) (by omega)
      convert this using 1; ring)
  have l3 : max 0 (τ - (2 * α + 2 * N - 3 * τ)) = 0 := max_eq_left (by omega)
  have l4 : max 0 (2 * α + τ - 1 - (α + N)) ≤ max 0 (α + τ - N) := max_le_max le_rfl (by omega)
  have dis := card_inter_add_card_inter_le H2 (u := α) (v := τ) (u' := τ) (v' := α + N) le_rfl
  omega

end ShiftGeom

end Selector
