import Mathlib

/-!
# The decreasing-mass order of the counts of one block

The `n + 1` counts of one block are ordered by mass `π(h) = 3^{-n} 2^h C(n,h)`. Since the ratio
`2(n-h)/(h+1)` decreases, the masses are nondecreasing up to the upper mode `mode n` and
nonincreasing afterward. The order (`massOrd`) starts at `mode n` and repeatedly adds the adjacent
count of larger mass, breaking extension ties to the left; its prefix of length `k + 1` is the
interval `[massStart n k, massStart n k + k]`. The file proves the properties used by the rank
lemma: prefixes are intervals, the order is onto `[0,n]`, and the masses along the order are
nonincreasing.
-/

namespace Selector

/-- `m(h) = 2^h C(n,h) = 3^n π(h)`. -/
def mass (n h : ℕ) : ℕ := 2 ^ h * n.choose h

/-- The upper mode `⌊(2n+2)/3⌋`: masses are nondecreasing up to it (`mass_mono_left`) and
nonincreasing from it on (`mass_anti_right`). -/
def mode (n : ℕ) : ℕ := (2 * n + 2) / 3

theorem mass_succ_mul (n h : ℕ) : mass n (h + 1) * (h + 1) = mass n h * (2 * (n - h)) := by
  unfold mass
  have := Nat.choose_succ_right_eq n h
  rw [pow_succ]
  calc 2 ^ h * 2 * n.choose (h + 1) * (h + 1) = 2 ^ h * 2 * (n.choose (h + 1) * (h + 1)) := by ring
    _ = 2 ^ h * 2 * (n.choose h * (n - h)) := by rw [this]
    _ = 2 ^ h * n.choose h * (2 * (n - h)) := by ring

theorem mass_le_succ (n h : ℕ) (hh : h < mode n) : mass n h ≤ mass n (h + 1) := by
  have hm := mass_succ_mul n h
  have h1 : h + 1 ≤ 2 * (n - h) := by unfold mode at hh; omega
  have : mass n h * (h + 1) ≤ mass n (h + 1) * (h + 1) := by
    rw [hm]; exact Nat.mul_le_mul_left _ h1
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos h)

theorem mass_succ_le (n h : ℕ) (hh : mode n ≤ h) : mass n (h + 1) ≤ mass n h := by
  have hm := mass_succ_mul n h
  have h1 : 2 * (n - h) ≤ h + 1 := by unfold mode at hh; omega
  have : mass n (h + 1) * (h + 1) ≤ mass n h * (h + 1) := by
    rw [hm]; exact Nat.mul_le_mul_left _ h1
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos h)

theorem mass_mono_left (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ mode n) : mass n a ≤ mass n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (mass_le_succ n b (by omega))

theorem mass_anti_right (n a b : ℕ) (ha : mode n ≤ a) (hab : a ≤ b) : mass n b ≤ mass n a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (mass_succ_le n b (by omega)).trans ih

theorem mode_le (n : ℕ) (hn : 1 ≤ n) : mode n ≤ n := by unfold mode; omega

/-- Greedy step: extend the interval `[l, l+k]` to the left (if `l > 0` and either the right end
is `n` or the right neighbour has mass at most that of the left neighbour; ties go left). -/
def extendLeft (n l k : ℕ) : Prop := 0 < l ∧ (n ≤ l + k ∨ mass n (l + k + 1) ≤ mass n (l - 1))

instance (n l k : ℕ) : Decidable (extendLeft n l k) := by unfold extendLeft; infer_instance

/-- Left end of the prefix of length `k + 1`. -/
def massStart (n : ℕ) : ℕ → ℕ
  | 0 => mode n
  | k + 1 => if extendLeft n (massStart n k) k then massStart n k - 1 else massStart n k

/-- The count at position `k` of the decreasing-mass order. -/
def massOrd (n : ℕ) : ℕ → ℕ
  | 0 => mode n
  | k + 1 => if extendLeft n (massStart n k) k then massStart n k - 1
      else massStart n k + k + 1

variable {n : ℕ}

theorem massStart_add_le (hn : 1 ≤ n) : ∀ k ≤ n, massStart n k + k ≤ n
  | 0, _ => by simp [massStart, mode_le n hn]
  | k + 1, hk => by
    have ih := massStart_add_le hn k (by omega)
    simp only [massStart]
    split_ifs with h
    · have := h.1; omega
    · unfold extendLeft at h
      by_cases h0 : massStart n k = 0
      · omega
      · have : ¬ n ≤ massStart n k + k := fun h' => h ⟨by omega, Or.inl h'⟩
        omega

theorem massStart_le_mode : ∀ k, massStart n k ≤ mode n
  | 0 => le_rfl
  | k + 1 => by
    simp only [massStart]
    split_ifs
    · have := massStart_le_mode k; omega
    · exact massStart_le_mode k

theorem mode_le_massStart_add : ∀ k, mode n ≤ massStart n k + k
  | 0 => by simp [massStart]
  | k + 1 => by
    have ih := mode_le_massStart_add k
    simp only [massStart]
    split_ifs with h
    · have := h.1; omega
    · omega

theorem massOrd_le (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) : massOrd n k ≤ n := by
  cases k with
  | zero => exact mode_le n hn
  | succ k =>
    have := massStart_add_le hn (k + 1) hk
    simp only [massOrd]
    simp only [massStart] at this
    split_ifs with h <;> simp only [h, ite_true, ite_false] at this <;> omega

/-- Every count of the prefix interval occurs among the first `k + 1` positions. -/
theorem massOrd_prefix : ∀ k h, massStart n k ≤ h → h ≤ massStart n k + k →
    ∃ k' ≤ k, massOrd n k' = h
  | 0, h, h1, h2 => ⟨0, le_rfl, by simp [massOrd, massStart] at *; omega⟩
  | k + 1, h, h1, h2 => by
    simp only [massStart] at h1 h2
    split_ifs at h1 h2 with hl
    · by_cases hh : h = massStart n k - 1
      · exact ⟨k + 1, le_rfl, by simp [massOrd, hl, hh]⟩
      · have := hl.1
        obtain ⟨k', hk', e⟩ := massOrd_prefix k h (by omega) (by omega)
        exact ⟨k', by omega, e⟩
    · by_cases hh : h = massStart n k + k + 1
      · exact ⟨k + 1, le_rfl, by simp [massOrd, hl, hh]⟩
      · obtain ⟨k', hk', e⟩ := massOrd_prefix k h h1 (by omega)
        exact ⟨k', by omega, e⟩

/-- The order is onto `[0, n]`. -/
theorem massOrd_surj (hn : 1 ≤ n) (h : ℕ) (hh : h ≤ n) : ∃ k ≤ n, massOrd n k = h := by
  have := massStart_add_le hn n le_rfl
  exact massOrd_prefix n h (by omega) (by omega)

/-- Everything outside the current prefix interval has mass at most that of the last count. -/
theorem mass_outside_le (hn : 1 ≤ n) : ∀ k ≤ n, ∀ h ≤ n,
    (h < massStart n k ∨ massStart n k + k < h) → mass n h ≤ mass n (massOrd n k)
  | 0, _, h, hh, hout => by
    simp only [massOrd, massStart] at hout ⊢
    rcases hout with h1 | h1
    · exact mass_mono_left n h _ h1.le le_rfl
    · exact mass_anti_right n _ h le_rfl (by omega)
  | k + 1, hk, h, hh, hout => by
    have hlm := massStart_le_mode (n := n) k
    have hrm := mode_le_massStart_add (n := n) k
    have hsk := massStart_add_le hn k (by omega)
    simp only [massStart] at hout
    simp only [massOrd]
    split_ifs at hout ⊢ with hl
    · -- extended left to `l - 1`
      obtain ⟨hl0, hcmp⟩ := hl
      rcases hout with h1 | h1
      · exact mass_mono_left n h _ (by omega) (by omega)
      · rcases hcmp with hc | hc
        · omega
        · exact (mass_anti_right n _ h (by omega) (by omega)).trans hc
    · -- extended right to `l + k + 1`
      unfold extendLeft at hl
      push Not at hl
      rcases hout with h1 | h1
      · have hl0 : 0 < massStart n k := by omega
        obtain ⟨_, hc⟩ := hl hl0
        exact (mass_mono_left n h (massStart n k - 1) (by omega) (by omega)).trans hc.le
      · exact mass_anti_right n _ h (by omega) h1.le

/-- The masses along the order are nonincreasing. -/
theorem mass_massOrd_succ_le (hn : 1 ≤ n) (k : ℕ) (hk : k + 1 ≤ n) :
    mass n (massOrd n (k + 1)) ≤ mass n (massOrd n k) := by
  apply mass_outside_le hn k (by omega) _ (massOrd_le hn _ hk)
  have hsk := massStart_add_le hn (k + 1) hk
  simp only [massStart] at hsk
  simp only [massOrd]
  split_ifs with hl
  · have := hl.1; left; omega
  · right; omega

theorem mass_massOrd_anti (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    mass n (massOrd n b) ≤ mass n (massOrd n a) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (mass_massOrd_succ_le hn b hb).trans (ih (by omega))

end Selector
