import Submission.Selector.PriceCert

/-!
# A fast kernel evaluation of the row check

`checkRow` evaluates the row function `S(κ) = c₀ + ∑ c ind(A, B, κ)` by direct substitution at
every knot, which costs `#knots × #indicators` rational operations in the kernel (about 100 s
and 20 GB for a high row). `fastRow` computes the same values in one pass:

* every indicator is a combination of steps `1[κ < m]` (`ind(A, B, κ) = (1/d) ∑_{t<d} 1[κ < M - t]`
  for `d = |A - B| > 0`, `M = max A B`; a single step at `A`, or at `A + 1` for the left limit,
  when `A = B`);
* the step weights are accumulated in a histogram over `m ∈ [0, 256)` stored in a perfect binary
  tree of depth 8 (`QTree`), so each step costs 8 node updates;
* a downward scan over the knots forms the suffix sums `∑_{m > κ} hist(m) = S(κ) - c₀` and tests
  them against the tariffs.

`fastRow_sound` shows `fastRow tar lo hi e R = true → checkRow tar lo hi e R = true`, and
`checkAt_of_fast` lifts it to `checkAt`, so the certificate statements are unchanged.

The tariff tables are checked one knot per declaration (`checkTariffAt`, glued by
`checkTariffAt_append` and `checkTariffs_of_at`), each through `tariffFast`, a natural-number
evaluation of the same rational (`tariff_eq_fast`, `checkTariffAt_of_fast`).

Measurements: notes/log/2026-12-14-price-cert-cost.md.
-/

namespace Selector

open Finset

/-- A perfect binary tree of rationals, indexed by the bits of a natural number (low bit first). -/
inductive QTree where
  | leaf (v : ℚ)
  | node (l r : QTree)

namespace QTree

/-- The zero tree of depth `n`. -/
def zero : ℕ → QTree
  | 0 => leaf 0
  | n + 1 => node (zero n) (zero n)

/-- Add `a` at index `i`. -/
def add : QTree → ℕ → ℚ → QTree
  | leaf v, _, a => leaf (v + a)
  | node l r, i, a => if i % 2 = 0 then node (l.add (i / 2) a) r else node l (r.add (i / 2) a)

/-- The entry at index `i`. -/
def get : QTree → ℕ → ℚ
  | leaf v, _ => v
  | node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- The tree has depth exactly `n` everywhere. -/
inductive Perfect : ℕ → QTree → Prop
  | leaf (v : ℚ) : Perfect 0 (leaf v)
  | node {n : ℕ} {l r : QTree} : Perfect n l → Perfect n r → Perfect (n + 1) (node l r)

theorem perfect_zero : ∀ n, Perfect n (zero n)
  | 0 => Perfect.leaf 0
  | n + 1 => Perfect.node (perfect_zero n) (perfect_zero n)

theorem get_zero : ∀ (n i : ℕ), (zero n).get i = 0
  | 0, _ => rfl
  | n + 1, i => by
    simp only [zero, get]
    split <;> exact get_zero n _

theorem Perfect.add {n : ℕ} {t : QTree} (h : Perfect n t) (i : ℕ) (a : ℚ) :
    Perfect n (t.add i a) := by
  induction h generalizing i with
  | leaf v => exact Perfect.leaf _
  | node hl hr ihl ihr =>
    simp only [QTree.add]
    split
    · exact Perfect.node (ihl _) hr
    · exact Perfect.node hl (ihr _)

theorem get_add {n : ℕ} {t : QTree} (h : Perfect n t) {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (a : ℚ) : (t.add i a).get j = t.get j + if i = j then a else 0 := by
  induction h generalizing i j with
  | leaf v =>
    simp only [pow_zero, Nat.lt_one_iff] at hi hj
    subst hi; subst hj
    simp [QTree.add, get]
  | @node n l r hl hr ihl ihr =>
    have hi2 : i / 2 < 2 ^ n := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0 <;>
      simp only [QTree.add, get, hi0, hj0, ↓reduceIte]
    · rw [ihl hi2 hj2]
      congr 1
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]
    · have : i ≠ j := by omega
      simp [this]
    · have : i ≠ j := by omega
      simp [this]
    · rw [ihr hi2 hj2]
      congr 1
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]

/-- `∑_{n ≤ j < 256} t(j)`. -/
def sufSum (t : QTree) (n : ℕ) : ℚ := ∑ j ∈ range 256, if n ≤ j then t.get j else 0

theorem sufSum_zero (n : ℕ) : (zero 8).sufSum n = 0 := by
  simp [sufSum, get_zero]

theorem sufSum_256 (t : QTree) : t.sufSum 256 = 0 := by
  unfold sufSum
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [ite_eq_right (by omega)]

theorem sufSum_step (t : QTree) {κ : ℕ} (hκ : κ < 256) :
    t.sufSum κ = t.sufSum (κ + 1) + t.get κ := by
  unfold sufSum
  have : ∀ j ∈ range 256, (if κ ≤ j then t.get j else 0) =
      (if κ + 1 ≤ j then t.get j else 0) + (if κ = j then t.get κ else 0) := by
    intro j _
    by_cases h1 : κ = j
    · subst h1; simp
    · by_cases h2 : κ + 1 ≤ j
      · simp [h1, h2, show κ ≤ j by omega]
      · simp [h1, h2, show ¬ κ ≤ j by omega]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]
  simp [hκ]

theorem sufSum_add {t : QTree} (h : Perfect 8 t) {i : ℕ} (hi : i < 256) (a : ℚ) (n : ℕ) :
    (t.add i a).sufSum n = t.sufSum n + if n ≤ i then a else 0 := by
  unfold sufSum
  have : ∀ j ∈ range 256, (if n ≤ j then (t.add i a).get j else 0) =
      (if n ≤ j then t.get j else 0) + (if i = j then (if n ≤ i then a else 0) else 0) := by
    intro j hj
    rw [mem_range] at hj
    rw [get_add h (by norm_num; omega) (by norm_num; omega)]
    by_cases e : i = j
    · subst e; by_cases h' : n ≤ i <;> simp [h']
    · simp [e]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]
  simp [hi]

end QTree

/-! ### Indicators as steps -/

/-- The histogram index of a step at `m` (steps at `m ≤ 0` never fire at a knot `κ ≥ 0`; steps at
`m ≥ 255` always fire at a knot `κ < 255`). -/
def stepIdx (m : ℤ) : ℕ := if m ≤ 0 then 0 else min m.toNat 255

theorem lt_stepIdx {κ : ℕ} (hκ : κ < 255) (m : ℤ) : κ < stepIdx m ↔ (κ : ℤ) < m := by
  unfold stepIdx
  split <;> omega

theorem stepIdx_lt (m : ℤ) : stepIdx m < 256 := by
  unfold stepIdx; split <;> omega

/-- Add the steps of one indicator `(c, A, B)`; `left` selects the left limit. -/
def addInd (left : Bool) (t : QTree) (e : ℚ × ℤ × ℤ) : QTree :=
  if e.2.1 = e.2.2 then t.add (stepIdx (if left then e.2.1 + 1 else e.2.1)) e.1
  else
    (List.range (e.2.1 - e.2.2).natAbs).foldl
      (fun t (k : ℕ) =>
        t.add (stepIdx (max e.2.1 e.2.2 - (k : ℤ))) (e.1 / ((e.2.1 - e.2.2).natAbs : ℚ))) t

/-- The step histogram of a list of indicators. -/
def buildT (left : Bool) (l : Inds) : QTree := l.foldl (addInd left) (QTree.zero 8)

theorem perfect_addInd {t : QTree} (h : QTree.Perfect 8 t) (left : Bool) (e : ℚ × ℤ × ℤ) :
    QTree.Perfect 8 (addInd left t e) := by
  unfold addInd
  split
  · exact h.add _ _
  · generalize List.range (e.2.1 - e.2.2).natAbs = l
    induction l generalizing t with
    | nil => exact h
    | cons k l ih => exact ih (h.add _ _)

theorem foldl_steps {t : QTree} (h : QTree.Perfect 8 t) (M : ℤ) (a : ℚ) (n : ℕ) (d : ℕ) :
    QTree.Perfect 8 ((List.range d).foldl (fun t (k : ℕ) => t.add (stepIdx (M - (k : ℤ))) a) t) ∧
    ((List.range d).foldl (fun t (k : ℕ) => t.add (stepIdx (M - (k : ℤ))) a) t).sufSum n =
      t.sufSum n + ∑ k ∈ range d, if n ≤ stepIdx (M - k) then a else 0 := by
  induction d with
  | zero => simp [h]
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]
    refine ⟨ih.1.add _ _, ?_⟩
    rw [QTree.sufSum_add ih.1 (stepIdx_lt _), ih.2]
    ring

/-- `∑_{k<d} a 1[κ < M - k] = a · min(d, max(0, M - κ))`. -/
theorem sum_steps (M κ : ℤ) (a : ℚ) (d : ℕ) :
    (∑ k ∈ range d, if κ < M - k then a else 0) = a * ((min (d : ℤ) (max 0 (M - κ)) : ℤ) : ℚ) := by
  induction d with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero]
    have : min (0 : ℤ) (max 0 (M - κ)) = 0 := by omega
    rw [this]; simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    by_cases h : κ < M - d
    · have : min ((d + 1 : ℕ) : ℤ) (max 0 (M - κ)) = min (d : ℤ) (max 0 (M - κ)) + 1 := by omega
      rw [ite_eq_left h, this]; push_cast; ring
    · have : min ((d + 1 : ℕ) : ℤ) (max 0 (M - κ)) = min (d : ℤ) (max 0 (M - κ)) := by omega
      rw [ite_eq_right h, this]; ring

theorem clamp_steps (c : ℚ) (A B : ℤ) (hAB : A ≠ B) (κ : ℤ) :
    c / ((A - B).natAbs : ℚ) * ((min ((A - B).natAbs : ℤ) (max 0 (max A B - κ)) : ℤ) : ℚ) =
      c * clampQ (((max A B - κ : ℤ) : ℚ) / |A - B|) := by
  set d : ℕ := (A - B).natAbs with hd
  have hd0 : 0 < d := by omega
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd0
  have habs : ((|A - B| : ℤ) : ℚ) = (d : ℚ) := by
    rw [hd, Nat.cast_natAbs]
  unfold clampQ
  rw [habs]
  set x : ℤ := max A B - κ with hx
  rcases le_or_gt x 0 with h | h
  · have e1 : min (d : ℤ) (max 0 x) = 0 := by omega
    have e2 : ((x : ℚ)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hdq.le
    rw [e1, max_eq_left (min_le_of_right_le e2)]; simp
  · rcases le_or_gt (d : ℤ) x with h' | h'
    · have e1 : min (d : ℤ) (max 0 x) = d := by omega
      have e2 : (1 : ℚ) ≤ (x : ℚ) / d := by
        rw [le_div_iff₀ hdq, one_mul]; exact_mod_cast h'
      rw [e1, min_eq_left e2, max_eq_right zero_le_one]
      push_cast; field_simp
    · have e1 : min (d : ℤ) (max 0 x) = x := by omega
      have e2 : (x : ℚ) / d ≤ 1 := by
        rw [div_le_one hdq]; exact_mod_cast h'.le
      have e3 : (0 : ℚ) ≤ (x : ℚ) / d := div_nonneg (by exact_mod_cast h.le) hdq.le
      rw [e1, min_eq_right e2, max_eq_right e3]
      ring

theorem sufSum_addInd {t : QTree} (h : QTree.Perfect 8 t) (left : Bool) (e : ℚ × ℤ × ℤ) {κ : ℕ}
    (hκ : κ < 255) :
    (addInd left t e).sufSum (κ + 1) = t.sufSum (κ + 1) +
      e.1 * (if left then indL e.2.1 e.2.2 κ else indK e.2.1 e.2.2 κ) := by
  obtain ⟨c, A, B⟩ := e
  simp only
  unfold addInd
  simp only
  by_cases hAB : A = B
  · rw [ite_eq_left hAB, QTree.sufSum_add h (stepIdx_lt _)]
    congr 1
    subst hAB
    have key : ∀ m : ℤ, (κ + 1 ≤ stepIdx m ↔ (κ : ℤ) < m) := fun m => lt_stepIdx hκ m
    cases left
    · simp only [Bool.false_eq_true, ite_false]
      unfold indK; rw [ite_eq_left rfl]
      by_cases h' : (κ : ℤ) < A
      · rw [ite_eq_left ((key A).2 h'), ite_eq_left h']; ring
      · rw [ite_eq_right (fun hh => h' ((key A).1 hh)), ite_eq_right h']; ring
    · simp only [ite_true]
      unfold indL; rw [ite_eq_left rfl]
      by_cases h' : (κ : ℤ) ≤ A
      · rw [ite_eq_left ((key (A + 1)).2 (by omega)), ite_eq_left h']; ring
      · rw [ite_eq_right (fun hh => h' (by have := (key (A + 1)).1 hh; omega)), ite_eq_right h']
        ring
  · rw [ite_eq_right hAB, (foldl_steps h _ _ _ _).2]
    congr 1
    have : ∀ k ∈ range (A - B).natAbs,
        (if κ + 1 ≤ stepIdx (max A B - (k : ℤ)) then c / ((A - B).natAbs : ℚ) else 0) =
          (if (κ : ℤ) < max A B - k then c / ((A - B).natAbs : ℚ) else 0) := by
      intro k _
      by_cases h' : (κ : ℤ) < max A B - k
      · rw [ite_eq_left (show κ + 1 ≤ _ from (lt_stepIdx hκ _).2 h'), ite_eq_left h']
      · rw [ite_eq_right (fun hh : κ + 1 ≤ _ => h' ((lt_stepIdx hκ _).1 hh)), ite_eq_right h']
    rw [sum_congr rfl this, sum_steps, clamp_steps c A B hAB]
    cases left <;> simp [indK, indL, hAB]

theorem sufSum_buildT_aux (left : Bool) (l : Inds) {κ : ℕ} (hκ : κ < 255) :
    ∀ t : QTree, QTree.Perfect 8 t →
      QTree.Perfect 8 (l.foldl (addInd left) t) ∧
      (l.foldl (addInd left) t).sufSum (κ + 1) =
        t.sufSum (κ + 1) + (if left then sumL l κ else sumK l κ) := by
  induction l with
  | nil => intro t h; cases left <;> simp [h, sumK, sumL]
  | cons e l ih =>
    intro t h
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih _ (perfect_addInd h left e)
    refine ⟨h1, ?_⟩
    rw [h2, sufSum_addInd h left e hκ]
    cases left <;> simp [sumK, sumL] <;> ring

theorem sufSum_buildT (left : Bool) (l : Inds) {κ : ℕ} (hκ : κ < 255) :
    (buildT left l).sufSum (κ + 1) = if left then sumL l κ else sumK l κ := by
  have := (sufSum_buildT_aux left l hκ _ (QTree.perfect_zero 8)).2
  rw [QTree.sufSum_zero, zero_add] at this
  exact this

theorem perfect_buildT (left : Bool) (l : Inds) : QTree.Perfect 8 (buildT left l) :=
  (sufSum_buildT_aux left l (κ := 0) (by norm_num) _ (QTree.perfect_zero 8)).1

/-! ### The scan -/

/-- The downward scan: at the call with `κ + 1` the accumulators hold the suffix sums
`∑_{j > κ}` of the two histograms, and knot `κ` is tested when `lo ≤ κ ≤ hi`. -/
def scanChk (tK tL : QTree) (tar : List ℚ) (lo hi : ℕ) (c0 R : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, _, _ => true
  | κ + 1, sK, sL =>
    (!(decide (lo ≤ κ) && decide (κ ≤ hi)) || (decide (R ≤ tar.getD κ 0 - c0 - sK) &&
      (κ == lo || decide (R ≤ tar.getD κ 0 - c0 - sL)))) &&
    scanChk tK tL tar lo hi c0 R κ (sK + tK.get κ) (sL + tL.get κ)

theorem scanChk_sound (tK tL : QTree) (tar : List ℚ) (lo hi : ℕ) (c0 R : ℚ) :
    ∀ n, n ≤ 256 → scanChk tK tL tar lo hi c0 R n (tK.sufSum n) (tL.sufSum n) = true →
      ∀ κ < n, lo ≤ κ → κ ≤ hi →
        R ≤ tar.getD κ 0 - c0 - tK.sufSum (κ + 1) ∧
          (κ = lo ∨ R ≤ tar.getD κ 0 - c0 - tL.sufSum (κ + 1)) := by
  intro n
  induction n with
  | zero => intro _ _ κ hκ; omega
  | succ n ih =>
    intro hn h κ hκ h1 h2
    simp only [scanChk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨hc, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hκ with hlt | heq
    · rw [← QTree.sufSum_step tK (by omega), ← QTree.sufSum_step tL (by omega)] at hrest
      exact ih (by omega) hrest κ hlt h1 h2
    · subst heq
      rcases hc with hc | hc
      · omega
      · exact hc

/-- **The fast row check.** -/
def fastRow (tar : List ℚ) (lo hi : ℕ) (e : ℚ × Inds) (R : ℚ) : Bool :=
  decide (hi < 255) && scanChk (buildT false e.2) (buildT true e.2) tar lo hi e.1 R 256 0 0

/-- **Soundness of the fast row check.** -/
theorem fastRow_sound {tar : List ℚ} {lo hi : ℕ} {e : ℚ × Inds} {R : ℚ}
    (h : fastRow tar lo hi e R = true) : checkRow tar lo hi e R = true := by
  unfold fastRow at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hhi, h⟩ := h
  have hs := scanChk_sound (buildT false e.2) (buildT true e.2) tar lo hi e.1 R 256 le_rfl
    (by rw [QTree.sufSum_256, QTree.sufSum_256]; exact h)
  unfold checkRow
  rw [List.all_eq_true]
  intro i hi'
  rw [List.mem_range] at hi'
  obtain ⟨a, b⟩ := hs (lo + i) (by omega) (by omega) (by omega)
  rw [sufSum_buildT false _ (by omega)] at a
  rw [sufSum_buildT true _ (by omega)] at b
  simp only [Bool.false_eq_true, ite_false, ite_true] at a b
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  push_cast at a b ⊢
  refine ⟨a, ?_⟩
  rcases b with b | b
  · left; omega
  · right; exact b

/-- `checkAt` with the fast row check. -/
def checkAtFast (tarOf : ℕ → List ℚ) (c s γ : ℕ) (low : Bool) (row : List RT) (extra : Inds)
    (R : ℚ) : Bool :=
  !(tarOf γ).isEmpty && rowOK c s low row &&
    fastRow (tarOf γ) (secLo s) (secHi s) (rowExpand (caseConsts c s) row extra) R

theorem checkAt_of_fast {tarOf : ℕ → List ℚ} {c s γ : ℕ} {low : Bool} {row : List RT}
    {extra : Inds} {R : ℚ} (h : checkAtFast tarOf c s γ low row extra R = true) :
    checkAt tarOf c s γ low row extra R = true := by
  unfold checkAtFast at h
  unfold checkAt
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, fastRow_sound h.2⟩

/-! ### Tariff tables in chunks

The kernel caches every intermediate value of one declaration, so a whole table in one
declaration peaks near 10 GB. `checkTariffAt γ tar a n` checks the knots `a, …, a + n - 1`; the
chunks are separate declarations, glued by `checkTariffAt_append`. -/

/-- The tariff check of the knots `a, …, a + n - 1`. -/
def checkTariffAt (γ : ℚ) (tar : List ℚ) (a n : ℕ) : Bool :=
  (List.range n).all fun i => tariff (((a + i : ℕ) : ℚ) / 144) γ == some (tar.getD (a + i) 0)

theorem checkTariffAt_append {γ : ℚ} {tar : List ℚ} {a n m : ℕ}
    (h1 : checkTariffAt γ tar a n = true) (h2 : checkTariffAt γ tar (a + n) m = true) :
    checkTariffAt γ tar a (n + m) = true := by
  unfold checkTariffAt at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range] at hi
  by_cases hin : i < n
  · exact h1 i (List.mem_range.mpr hin)
  · have := h2 (i - n) (List.mem_range.mpr (by omega))
    rwa [show a + n + (i - n) = a + i by omega] at this

theorem checkTariffs_of_at {γ : ℚ} {tar : List ℚ} (h : checkTariffAt γ tar 0 145 = true) :
    checkTariffs γ tar = true := by
  unfold checkTariffAt at h
  unfold checkTariffs
  simpa using h


/-! ### A fast evaluation of the tariff

`tariff` spends most of its kernel time in `tilt` (32 rounded squarings of rationals) and in the
20-term `atanhSum` of `logCore` (rational powers through `Int.pow`). `tariffFast` computes the same
rational: the last 31 squarings run on numerators over `10²²` (`iterSqN`), the series is one
natural-number sum over the common denominator `b³⁹ lcm(1, 3, …, 39)` (`atanhNum`), and powers of
`u ≥ 0` use `Nat.pow` (`powF`). `tariff_eq_fast` proves `tariff = tariffFast`, so
`checkTariffAt_of_fast` gives the unchanged `checkTariffAt` statements (about 20 ms of kernel time
per knot instead of about 60 ms). -/

/-- One rounded squaring of `log_moment_hi` on the numerator over `10²²`. -/
def sqUpN (n : ℕ) : ℕ := n * n / 10 ^ 22 + 1

/-- `k` rounded squarings on numerators. -/
def iterSqN : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterSqN k (sqUpN n)

theorem ratFloor_eq (q : ℚ) : q.floor = ⌊q⌋ := by rw [Rat.floor_def', Rat.floor_def]

theorem sqUp_natDiv (n : ℕ) : sqUp ((n : ℚ) / 10 ^ 22) = ((sqUpN n : ℕ) : ℚ) / 10 ^ 22 := by
  unfold sqUp sqUpN
  have h : (n : ℚ) / 10 ^ 22 * ((n : ℚ) / 10 ^ 22) * 10 ^ 22 =
      ((n * n : ℕ) : ℚ) / ((10 ^ 22 : ℕ) : ℚ) := by
    push_cast; ring
  rw [h, ratFloor_eq, Rat.floor_natCast_div_natCast]
  have e : ((n * n : ℕ) : ℤ) / ((10 ^ 22 : ℕ) : ℤ) = ((n * n / 10 ^ 22 : ℕ) : ℤ) :=
    (Int.natCast_div _ _).symm
  rw [e]
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]

theorem iterSq_natDiv : ∀ (k n : ℕ),
    iterSq k ((n : ℚ) / 10 ^ 22) = ((iterSqN k n : ℕ) : ℚ) / 10 ^ 22
  | 0, n => rfl
  | k + 1, n => by
    show iterSq k (sqUp ((n : ℚ) / 10 ^ 22)) = ((iterSqN k (sqUpN n) : ℕ) : ℚ) / 10 ^ 22
    rw [sqUp_natDiv, iterSq_natDiv k]

/-- `tilt` with the last `31` squarings on natural numerators. -/
def tiltFast (t : ℚ) : ℚ :=
  ((iterSqN 31
      ((1 / (1 - t / 2 ^ 32) * (1 / (1 - t / 2 ^ 32)) * 10 ^ 22).floor + 1).toNat : ℕ) : ℚ) /
    10 ^ 22

theorem tilt_eq_fast (t : ℚ) : tilt t = tiltFast t := by
  unfold tilt tiltFast
  set r := 1 / (1 - t / 2 ^ 32)
  show iterSq 31 (sqUp r) = _
  have h0 : 0 ≤ (r * r * 10 ^ 22).floor + 1 := by
    rw [ratFloor_eq]
    have : (0 : ℚ) ≤ r * r * 10 ^ 22 := mul_nonneg (mul_self_nonneg r) (by norm_num)
    have := Int.floor_nonneg.mpr this
    omega
  have e : sqUp r = ((((r * r * 10 ^ 22).floor + 1).toNat : ℕ) : ℚ) / 10 ^ 22 := by
    unfold sqUp
    congr 1
    have := Int.toNat_of_nonneg h0
    exact_mod_cast this.symm
  rw [e, iterSq_natDiv]


/-! ### `logCore` on natural numbers -/

/-- `lcm(1, 3, …, 39)`. -/
def atanhL : ℕ := 166966608033225

theorem atanhL_dvd : ∀ j < 20, (2 * j + 1) ∣ atanhL := by decide

/-- `∑_{j<n} a^{2j+1} b^{38-2j} L/(2j+1)`. -/
def atanhNum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => atanhNum a b j + a ^ (2 * j + 1) * b ^ (38 - 2 * j) * (atanhL / (2 * j + 1))

/-- `u^n` through natural powers for `u ≥ 0`. -/
def powF (u : ℚ) (n : ℕ) : ℚ :=
  if 0 ≤ u then ((u.num.toNat ^ n : ℕ) : ℚ) / ((u.den ^ n : ℕ) : ℚ) else u ^ n

theorem ratNonneg_eq {u : ℚ} (h : 0 ≤ u) : u = (u.num.toNat : ℚ) / (u.den : ℚ) := by
  have h1 : (u.num.toNat : ℤ) = u.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  have h2 : ((u.num.toNat : ℕ) : ℚ) = (u.num : ℚ) := by exact_mod_cast h1
  rw [h2]
  exact (Rat.num_div_den u).symm

theorem powF_eq (u : ℚ) (n : ℕ) : powF u n = u ^ n := by
  unfold powF
  split
  · next h =>
    conv_rhs => rw [ratNonneg_eq h]
    push_cast
    rw [div_pow]
  · rfl

/-- `atanhSum` through natural numbers for `u ≥ 0`. -/
def atanhSumF (u : ℚ) : ℚ :=
  if 0 ≤ u then 2 * ((atanhNum u.num.toNat u.den 20 : ℕ) : ℚ) / ((u.den ^ 39 * atanhL : ℕ) : ℚ)
  else atanhSum u

theorem atanhSum_fold (u : ℚ) :
    atanhSum u = 2 * ∑ i ∈ Finset.range 20, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) := by
  have key : ∀ (m : ℕ) (c : ℚ), (List.range m).foldl
      (fun (acc : ℚ) (j : ℕ) => acc + u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)) c =
      c + ∑ i ∈ Finset.range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]
      ring
  unfold atanhSum
  rw [key]
  ring

theorem atanhNum_eq (a b : ℕ) : ∀ n, (atanhNum a b n : ℚ) =
    ∑ j ∈ Finset.range n, ((a ^ (2 * j + 1) * b ^ (38 - 2 * j) * (atanhL / (2 * j + 1)) : ℕ) : ℚ)
  | 0 => by simp [atanhNum]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← atanhNum_eq a b n]
    simp only [atanhNum]
    push_cast
    ring

theorem atanhSum_eq_fast (u : ℚ) : atanhSum u = atanhSumF u := by
  unfold atanhSumF
  split
  · next h =>
    rw [atanhSum_fold, atanhNum_eq, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    have hc : ((atanhL / (2 * j + 1) : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) = (atanhL : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (atanhL_dvd j hj)
    have hp : (u.den : ℚ) ^ (38 - 2 * j) * (u.den : ℚ) ^ (2 * j + 1) = (u.den : ℚ) ^ 39 := by
      rw [← pow_add]; congr 1; omega
    have hL : (atanhL : ℚ) ≠ 0 := by norm_num [atanhL]
    have h2 : ((2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    conv_lhs => rw [ratNonneg_eq h]
    push_cast at hc ⊢
    rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
    rw [← hc, ← hp]
    ring
  · rfl

/-- `logCore` through natural powers. -/
def logCoreF (x : ℚ) : ℚ × ℚ :=
  let u := (x - 1) / (x + 1)
  let lo := atanhSumF u
  let hi := lo + 2 * powF u 41 / (41 * (1 - powF u 2))
  (((lo * 10 ^ 18).floor : ℚ) / 10 ^ 18, ((hi * 10 ^ 18).floor + 1 : ℚ) / 10 ^ 18)

theorem logCore_eq_fast (x : ℚ) : logCore x = logCoreF x := by
  unfold logCore logCoreF
  simp only [atanhSum_eq_fast, powF_eq]

def logBoundsF : ℕ → ℚ → Option (ℚ × ℚ)
  | 0, _ => none
  | fuel + 1, x =>
    if x ≤ 0 then none
    else if x < 1 then (logBoundsF fuel (1 / x)).map fun p => (-p.2, -p.1)
    else if 2 < x then
      (logBoundsF fuel (x / 2)).map fun p => (p.1 + (logCoreF 2).1, p.2 + (logCoreF 2).2)
    else some (logCoreF x)

theorem logBounds_eq_fast : ∀ (fuel : ℕ) (x : ℚ), logBounds fuel x = logBoundsF fuel x
  | 0, _ => rfl
  | fuel + 1, x => by
    rw [logBounds, logBoundsF]
    simp only [logCore_eq_fast, logBounds_eq_fast fuel]

/-- `lmh` through `tiltFast`. -/
def lmhFast (t : ℚ) : Option ℚ :=
  let r := tiltFast t
  match logBoundsF 64 r, logBoundsF 64 ((1 + 2 * r) / 3) with
  | some p, some p' => if t ≤ p.1 then some p'.2 else none
  | _, _ => none

theorem lmh_eq_fast (t : ℚ) : lmh t = lmhFast t := by
  unfold lmh lmhFast
  rw [tilt_eq_fast]
  simp only [logBounds_eq_fast]
  rfl

/-- `tariff` through `tiltFast`. -/
def tariffFast (p γ : ℚ) : Option ℚ :=
  let u := p / γ
  let b := tiltWeight p
  if 0 < b ∧ b < 1 then
    match lmhFast (-2 * u / b), lmhFast (2 * u / (1 - b)) with
    | some A, some B => some (u - b * A - (1 - b) * B)
    | _, _ => none
  else none

theorem tariff_eq_fast (p γ : ℚ) : tariff p γ = tariffFast p γ := by
  unfold tariff tariffFast
  simp only [lmh_eq_fast]
  rfl

/-- `checkTariffAt` through `tariffFast`. -/
def checkTariffAtF (γ : ℚ) (tar : List ℚ) (a n : ℕ) : Bool :=
  (List.range n).all fun i => tariffFast (((a + i : ℕ) : ℚ) / 144) γ == some (tar.getD (a + i) 0)

theorem checkTariffAt_of_fast {γ : ℚ} {tar : List ℚ} {a n : ℕ}
    (h : checkTariffAtF γ tar a n = true) : checkTariffAt γ tar a n = true := by
  unfold checkTariffAtF at h
  unfold checkTariffAt
  simpa only [tariff_eq_fast] using h

end Selector
