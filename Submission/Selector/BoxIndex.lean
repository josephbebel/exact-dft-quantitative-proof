import Submission.Selector.SolveCost

set_option autoImplicit false

/-! # The box as words: type index and digit decoding

Phase B, step B6b (RAM weight stage, pure part). The RAM stores the solved weight as a table
indexed by the position of a type in `Selector.Solve.boxList d n` (lexicographic, block `0`
most significant), and enumerates the box by that position. Both directions are words:

* `typeIdx n u = Σ_i u_i (n+1)^(d−1−i)` (`typeIdx_cons`): `boxList.getD (typeIdx n u) = u` on
  the box (`getD_typeIdx`), and `typeIdx n u < (n+1)^d`;
* `digit n d c i = c / (n+1)^(d−1−i) % (n+1)`: `boxList.getD c = digit n d c` for
  `c < (n+1)^d` (`getD_boxList`);
* `typeMask_eq_range`: the right side of the solve is a sum over the index range of the box;
* `typeEntry_digits`: the system entries are products of the single `(n+1)²` Krawtchouk
  table `krawPos − krawNeg` read at digits (`Selector.Solve.typeEntry_eq`). -/

namespace Selector.BoxIndex
open Finset Selector Selector.Solve

/-- `getD` in a concatenation of blocks of equal length `k`. -/
theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (k : ℕ) (hf : ∀ a, (f a).length = k)
    (x : α) : ∀ (m a r : ℕ), a < m → r < k →
      ((List.range m).flatMap f).getD (a * k + r) x = (f a).getD r x
  | 0, a, r, ha, _ => absurd ha (Nat.not_lt_zero a)
  | m + 1, a, r, ha, hr => by
    have hlen : ((List.range m).flatMap f).length = m * k := by
      rw [List.length_flatMap]
      simp only [hf, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases ham : a < m
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact getD_flatMap_range f k hf x m a r ham hr
    · have : a = m := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

/-- The position of a type in `boxList`. -/
def typeIdx (n : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d + 1, u => u 0 * (n + 1) ^ d + typeIdx n (Fin.tail u)

theorem typeIdx_lt (n : ℕ) : ∀ {d : ℕ} (u : Fin d → ℕ), (∀ i, u i ≤ n) → typeIdx n u < (n + 1) ^ d
  | 0, _, _ => by simp [typeIdx]
  | d + 1, u, hu => by
    have h1 := typeIdx_lt n (Fin.tail u) fun i => hu _
    have h0 := hu 0
    unfold typeIdx
    calc u 0 * (n + 1) ^ d + typeIdx n (Fin.tail u) < u 0 * (n + 1) ^ d + (n + 1) ^ d := by omega
      _ = (u 0 + 1) * (n + 1) ^ d := by ring
      _ ≤ (n + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ (d + 1) := by ring

theorem boxList_length (d n : ℕ) : (boxList d n).length = (n + 1) ^ d := length_boxList d n

/-- **Reading `boxList` at the type index.** -/
theorem getD_typeIdx (n : ℕ) : ∀ {d : ℕ} (u : Fin d → ℕ), (∀ i, u i ≤ n) →
    (boxList d n).getD (typeIdx n u) 0 = u
  | 0, u, _ => by
    simp only [boxList, typeIdx, List.getD_cons_zero]
    exact Subsingleton.elim _ _
  | d + 1, u, hu => by
    have ht := getD_typeIdx n (Fin.tail u) fun i => hu _
    have hlt := typeIdx_lt n (Fin.tail u) fun i => hu _
    unfold boxList typeIdx
    rw [getD_flatMap_range (fun a => (boxList d n).map fun v => (Fin.cons a v : Fin (d + 1) → ℕ))
      ((n + 1) ^ d) (fun a => by rw [List.length_map, boxList_length]) 0 (n + 1) (u 0) _
      (by have := hu 0; omega) hlt]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, boxList_length]; exact hlt),
      List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [boxList_length]; exact hlt)] at ht
    rw [ht]
    exact Fin.cons_self_tail u

/-- Digit `i` of a box index (block `0` most significant). -/
def digit (n d c : ℕ) (i : ℕ) : ℕ := c / (n + 1) ^ (d - 1 - i) % (n + 1)

/-- **Decoding a box index into its type.** -/
theorem getD_boxList (n : ℕ) : ∀ (d c : ℕ), c < (n + 1) ^ d →
    (boxList d n).getD c 0 = fun i : Fin d => digit n d c i
  | 0, c, _ => by funext i; exact i.elim0
  | d + 1, c, hc => by
    have hq : 0 < (n + 1) ^ d := pow_pos (Nat.succ_pos n) d
    have hc' : c = c / (n + 1) ^ d * (n + 1) ^ d + c % (n + 1) ^ d := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod c _).symm
    have ha : c / (n + 1) ^ d < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hq]; rw [pow_succ'] at hc; linarith
    have hr : c % (n + 1) ^ d < (n + 1) ^ d := Nat.mod_lt _ hq
    have ih := getD_boxList n d (c % (n + 1) ^ d) hr
    unfold boxList
    rw [hc', getD_flatMap_range (fun a => (boxList d n).map fun v => (Fin.cons a v : Fin (d + 1) → ℕ))
      ((n + 1) ^ d) (fun a => by rw [List.length_map, boxList_length]) 0 (n + 1) _ _ ha hr]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, boxList_length]; exact hr),
      List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [boxList_length]; exact hr)] at ih
    rw [ih, ← hc']
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, digit, Fin.val_zero]
      rw [show d + 1 - 1 - 0 = d by omega, Nat.mod_eq_of_lt ha]
    · simp only [Fin.cons_succ, digit, Fin.val_succ]
      rw [show d + 1 - 1 - (i.val + 1) = d - 1 - i.val by omega]
      have hi := i.2
      have hsplit : (n + 1) ^ d = (n + 1) ^ (d - 1 - i.val) * (n + 1) ^ (i.val + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero _))]

/-- **The right side over the box index range.** -/
theorem typeMask_eq_range {d : ℕ} (n : ℕ) (x : (Fin d → ℕ) → ℚ) (h : Fin d → ℕ) :
    typeMask n x h = ∑ c ∈ range ((n + 1) ^ d),
      x (fun i => digit n d c i) * typeEntry n h (fun i => digit n d c i) := by
  unfold typeMask
  rw [sum_enum (boxList d n) (boxList_nodup d n) (box d n)
    (fun u => by rw [mem_boxList, mem_box]), boxList_length]
  exact sum_congr rfl fun c hc => by rw [getD_boxList n d c (mem_range.1 hc)]

/-- **System entries from the single Krawtchouk table** read at digits. -/
theorem typeEntry_digits {d : ℕ} (n : ℕ) (h : Fin d → ℕ) (c : ℕ) :
    typeEntry n h (fun i => digit n d c i) =
      ∏ i, ((krawPos n (h i) (digit n d c i) : ℤ) - krawNeg n (h i) (digit n d c i)) :=
  typeEntry_eq n h _

end Selector.BoxIndex
