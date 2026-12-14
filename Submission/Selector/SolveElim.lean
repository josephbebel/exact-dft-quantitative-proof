import Mathlib

set_option autoImplicit false

/-! # Gaussian elimination without pivoting

Phase B, step B5 (`notes/dft-phaseB-design.md`, decision (a)). The weights of the exact-mass
selector come from a linear solve `G y = t` with a positive definite Gram matrix `G`. The RAM
has no tests on scalars, so the solve is elimination **without pivoting**: every division is by
a pivot, and the pivots of a positive definite matrix are positive.

Representation (RAM-shaped): a square table of size `m` is a function `A : ℕ → ℕ → K` read at
indices `< m` (a `Tape` of `m²` scalars read at `i·m + j`), a vector is `b : ℕ → K` read at
indices `< m`. One elimination step (`schur`) is the Schur complement of the `(0,0)` entry,
re-indexed from `0`; it does not depend on `m`. Stage `k` is `schur^[k] A` (`stage`), a table
of size `m - k`, and its `(0,0)` entry is the `k`-th pivot (`pivot`). `solve` is forward
elimination followed by back substitution, written as one recursion on the size.

* `solve_spec`: if every pivot is nonzero, `solve m A b` solves `A y = b`.
* `PD.pivot_pos`: for a symmetric positive definite table every pivot is positive.
* `solve_map`, `pivot_map`: elimination commutes with field homomorphisms (`ℚ → ℂ` for the
  scalar registers of the RAM).
* `stage_succ'`, `stageRhs_succ'`, `solve_backsub`: the loop form a RAM mirrors — a forward
  loop `T⁽ᵏ⁺¹⁾ = schur T⁽ᵏ⁾`, `b⁽ᵏ⁺¹⁾ = schurRhs T⁽ᵏ⁾ b⁽ᵏ⁾`, then a descending loop
  `y_k = (b⁽ᵏ⁾_0 − ∑_j T⁽ᵏ⁾(0,j+1) y_{k+1+j}) / pivot_k`.
* `elimOps`, `elimOps_le`: the number of field operations, `≤ 2(m+1)^3`.
-/

namespace Selector.Solve

open Finset

section Field

variable {K : Type*} [Field K]

/-- One elimination step: the Schur complement of the `(0,0)` entry, re-indexed from `0`.
Entry `(i,j)` is `A(i+1,j+1) − A(i+1,0)·A(0,j+1)/A(0,0)`. -/
def schur (A : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun i j => A (i + 1) (j + 1) - A (i + 1) 0 * A 0 (j + 1) / A 0 0

/-- The right side after one elimination step. -/
def schurRhs (A : ℕ → ℕ → K) (b : ℕ → K) : ℕ → K :=
  fun i => b (i + 1) - A (i + 1) 0 * b 0 / A 0 0

/-- The stage-`k` table (size `m − k`). -/
def stage (A : ℕ → ℕ → K) (k : ℕ) : ℕ → ℕ → K := schur^[k] A

/-- The `k`-th pivot: the `(0,0)` entry of the stage-`k` table. -/
def pivot (A : ℕ → ℕ → K) (k : ℕ) : K := stage A k 0 0

theorem pivot_zero (A : ℕ → ℕ → K) : pivot A 0 = A 0 0 := rfl

theorem pivot_succ (A : ℕ → ℕ → K) (k : ℕ) : pivot A (k + 1) = pivot (schur A) k := by
  simp only [pivot, stage, Function.iterate_succ_apply]

/-- **Elimination without pivoting** on a size-`m` table: eliminate the first unknown, solve
the Schur complement system, back-substitute. -/
def solve : ℕ → (ℕ → ℕ → K) → (ℕ → K) → ℕ → K
  | 0, _, _ => fun _ => 0
  | m + 1, A, b =>
    let y := solve m (schur A) (schurRhs A b)
    fun i => match i with
      | 0 => (b 0 - ∑ j ∈ range m, A 0 (j + 1) * y j) / A 0 0
      | i + 1 => y i

theorem solve_succ_zero (m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K) :
    solve (m + 1) A b 0 =
      (b 0 - ∑ j ∈ range m, A 0 (j + 1) * solve m (schur A) (schurRhs A b) j) / A 0 0 := rfl

theorem solve_succ_succ (m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K) (i : ℕ) :
    solve (m + 1) A b (i + 1) = solve m (schur A) (schurRhs A b) i := rfl

/-- **Correctness**: if the first `m` pivots are nonzero, `y = solve m A b` satisfies
`∑_{j<m} A(i,j) y(j) = b(i)` for every `i < m`. No symmetry is needed. -/
theorem solve_spec : ∀ (m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K), (∀ k < m, pivot A k ≠ 0) →
    ∀ i < m, ∑ j ∈ range m, A i j * solve m A b j = b i
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, A, b, hp, i, hi => by
    have hp0 : A 0 0 ≠ 0 := hp 0 (Nat.succ_pos m)
    have hp' : ∀ k < m, pivot (schur A) k ≠ 0 := fun k hk => by
      rw [← pivot_succ]; exact hp (k + 1) (by omega)
    set y := solve m (schur A) (schurRhs A b) with hy
    have ih := solve_spec m (schur A) (schurRhs A b) hp'
    set S := ∑ j ∈ range m, A 0 (j + 1) * y j with hS
    rw [sum_range_succ']
    simp only [solve_succ_succ, solve_succ_zero, ← hy, ← hS]
    match i with
    | 0 =>
      field_simp
      ring
    | i + 1 =>
      have hi' : i < m := by omega
      have e := ih i hi'
      have hsplit : ∑ j ∈ range m, schur A i j * y j =
          ∑ j ∈ range m, A (i + 1) (j + 1) * y j - A (i + 1) 0 / A 0 0 * S := by
        rw [hS, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [schur]; ring
      rw [hsplit] at e
      simp only [schurRhs] at e
      have : ∑ j ∈ range m, A (i + 1) (j + 1) * y j =
          b (i + 1) - A (i + 1) 0 * b 0 / A 0 0 + A (i + 1) 0 / A 0 0 * S := by
        rw [← e]; ring
      rw [this]
      field_simp
      ring

/-! ### Field homomorphisms -/

variable {L : Type*} [Field L]

theorem schur_map (f : K →+* L) (A : ℕ → ℕ → K) :
    schur (fun i j => f (A i j)) = fun i j => f (schur A i j) := by
  funext i j; simp [schur, map_div₀]

theorem schurRhs_map (f : K →+* L) (A : ℕ → ℕ → K) (b : ℕ → K) :
    schurRhs (fun i j => f (A i j)) (fun i => f (b i)) = fun i => f (schurRhs A b i) := by
  funext i; simp [schurRhs, map_div₀]

theorem pivot_map (f : K →+* L) : ∀ (k : ℕ) (A : ℕ → ℕ → K),
    pivot (fun i j => f (A i j)) k = f (pivot A k)
  | 0, _ => rfl
  | k + 1, A => by rw [pivot_succ, pivot_succ, schur_map, pivot_map f k]

/-- Elimination commutes with field homomorphisms (no hypothesis: `map_div₀` holds even when
a pivot vanishes). -/
theorem solve_map (f : K →+* L) : ∀ (m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K),
    solve m (fun i j => f (A i j)) (fun i => f (b i)) = fun i => f (solve m A b i)
  | 0, _, _ => by funext i; simp [solve]
  | m + 1, A, b => by
    funext i
    have ih := solve_map f m (schur A) (schurRhs A b)
    rcases i with _ | i
    · rw [solve_succ_zero, solve_succ_zero, schur_map, schurRhs_map, ih]
      simp [map_div₀, map_sub, map_sum, map_mul]
    · rw [solve_succ_succ, solve_succ_succ, schur_map, schurRhs_map, ih]

/-! ### Loop form (for the RAM): stage tables and descending back substitution -/

/-- The right side at stage `k`. -/
def stageRhs : (ℕ → ℕ → K) → (ℕ → K) → ℕ → ℕ → K
  | _, b, 0 => b
  | A, b, k + 1 => stageRhs (schur A) (schurRhs A b) k

theorem stage_succ (A : ℕ → ℕ → K) (k : ℕ) : stage A (k + 1) = stage (schur A) k := by
  simp only [stage, Function.iterate_succ_apply]

/-- Stage `k+1` is one elimination step on stage `k` (the forward loop). -/
theorem stage_succ' (A : ℕ → ℕ → K) (k : ℕ) : stage A (k + 1) = schur (stage A k) := by
  simp only [stage, Function.iterate_succ_apply']

theorem stageRhs_succ' : ∀ (A : ℕ → ℕ → K) (b : ℕ → K) (k : ℕ),
    stageRhs A b (k + 1) = schurRhs (stage A k) (stageRhs A b k)
  | _, _, 0 => rfl
  | A, b, k + 1 => by
    rw [stageRhs, stageRhs_succ' (schur A) (schurRhs A b) k, ← stage_succ]; rfl

/-- The unknowns from position `k` on are the solution of the stage-`k` system. -/
theorem solve_shift : ∀ (k m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K) (i : ℕ),
    solve (m + k) A b (k + i) = solve m (stage A k) (stageRhs A b k) i
  | 0, m, A, b, i => by simp [stage, stageRhs]
  | k + 1, m, A, b, i => by
    rw [show m + (k + 1) = (m + k) + 1 by omega, show k + 1 + i = (k + i) + 1 by omega,
      solve_succ_succ, solve_shift k m (schur A) (schurRhs A b) i, stage_succ, stageRhs]

/-- **Back substitution, descending loop body**: for `k < m`,
`y_k = (b⁽ᵏ⁾_0 − ∑_{j < m-k-1} T⁽ᵏ⁾(0,j+1) y_{k+1+j}) / pivot_k`, with `T⁽ᵏ⁾ = stage A k` and
`b⁽ᵏ⁾ = stageRhs A b k`. -/
theorem solve_backsub (m : ℕ) (A : ℕ → ℕ → K) (b : ℕ → K) (k : ℕ) (hk : k < m) :
    solve m A b k = (stageRhs A b k 0 - ∑ j ∈ range (m - k - 1),
      stage A k 0 (j + 1) * solve m A b (k + 1 + j)) / pivot A k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 + k := ⟨m - k - 1, by omega⟩
  have h0 := solve_shift k (r + 1) A b 0
  rw [Nat.add_zero k] at h0
  rw [h0, solve_succ_zero, show r + 1 + k - k - 1 = r by omega]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  have h1 := solve_shift (k + 1) r A b j
  rw [show r + (k + 1) = r + 1 + k by omega] at h1
  rw [h1, stage_succ', stageRhs_succ']

end Field

/-! ### Positive definite tables have positive pivots -/

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The quadratic form `∑_{i,j<m} v_i A_{ij} v_j`. -/
def qf (m : ℕ) (A : ℕ → ℕ → K) (v : ℕ → K) : K :=
  ∑ i ∈ range m, ∑ j ∈ range m, v i * A i j * v j

/-- Symmetry on `[0,m)²`. -/
def Symm (m : ℕ) (A : ℕ → ℕ → K) : Prop := ∀ i < m, ∀ j < m, A i j = A j i

/-- Positive definiteness on `[0,m)`: symmetric, and `qf > 0` on every vector that is nonzero
somewhere below `m`. -/
def PD (m : ℕ) (A : ℕ → ℕ → K) : Prop :=
  Symm m A ∧ ∀ v : ℕ → K, (∃ i < m, v i ≠ 0) → 0 < qf m A v

theorem PD.corner_pos {m : ℕ} {A : ℕ → ℕ → K} (h : PD (m + 1) A) : 0 < A 0 0 := by
  have := h.2 (fun i => if i = 0 then 1 else 0) ⟨0, Nat.succ_pos m, by simp⟩
  simpa [qf, sum_range_succ'] using this

theorem Symm.schur {m : ℕ} {A : ℕ → ℕ → K} (h : Symm (m + 1) A) : Symm m (schur A) := by
  intro i hi j hj
  simp only [Solve.schur]
  rw [h (i + 1) (by omega) (j + 1) (by omega), h (i + 1) (by omega) 0 (by omega),
    h 0 (by omega) (j + 1) (by omega)]
  ring

/-- Completing the square: the form of `A` at `(v₀, v')` with `v₀ = −(∑_j A(0,j+1) v'_j)/A(0,0)`
is the form of the Schur complement at `v'`. -/
theorem qf_schur {m : ℕ} {A : ℕ → ℕ → K} (hs : Symm (m + 1) A) (hp : A 0 0 ≠ 0)
    (v : ℕ → K) :
    qf (m + 1) A (fun i => match i with
      | 0 => -(∑ j ∈ range m, A 0 (j + 1) * v j) / A 0 0
      | i + 1 => v i) = qf m (schur A) v := by
  set S := ∑ j ∈ range m, A 0 (j + 1) * v j with hS
  have hS' : ∑ i ∈ range m, v i * A (i + 1) 0 = S := by
    rw [hS]; refine sum_congr rfl fun i hi => ?_
    rw [hs (i + 1) (by simp at hi; omega) 0 (by omega)]; ring
  have e1 : qf m (schur A) v =
      ∑ i ∈ range m, ∑ j ∈ range m, v i * A (i + 1) (j + 1) * v j - S * S / A 0 0 := by
    have hSS : S * S = (∑ i ∈ range m, v i * A (i + 1) 0) * (∑ j ∈ range m, A 0 (j + 1) * v j) := by
      rw [hS', hS]
    rw [qf, hSS, sum_mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [schur]; ring
  set v0 := -(∑ j ∈ range m, A 0 (j + 1) * v j) / A 0 0 with hv0
  have e2 : qf (m + 1) A (fun i => match i with
      | 0 => v0
      | i + 1 => v i) =
      ∑ i ∈ range m, ∑ j ∈ range m, v i * A (i + 1) (j + 1) * v j +
        ∑ i ∈ range m, v i * A (i + 1) 0 * v0 +
        ∑ j ∈ range m, v0 * A 0 (j + 1) * v j + v0 * A 0 0 * v0 := by
    rw [qf, sum_range_succ']
    simp only [sum_range_succ', sum_add_distrib]
    ring
  have e3 : ∑ i ∈ range m, v i * A (i + 1) 0 * v0 = S * v0 := by rw [← sum_mul, hS']
  have e4 : ∑ j ∈ range m, v0 * A 0 (j + 1) * v j = v0 * S := by
    rw [hS, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, e4, hv0, ← hS]
  field_simp
  ring

theorem PD.schur {m : ℕ} {A : ℕ → ℕ → K} (h : PD (m + 1) A) : PD m (schur A) := by
  refine ⟨h.1.schur, fun v ⟨i, hi, hv⟩ => ?_⟩
  rw [← qf_schur h.1 h.corner_pos.ne']
  exact h.2 _ ⟨i + 1, by omega, hv⟩

/-- **Positive pivots**: every pivot of a positive definite table is positive. -/
theorem PD.pivot_pos : ∀ {m : ℕ} {A : ℕ → ℕ → K}, PD m A → ∀ k < m, 0 < pivot A k
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, A, h, 0, _ => h.corner_pos
  | m + 1, A, h, k + 1, hk => by
    rw [pivot_succ]; exact h.schur.pivot_pos k (by omega)

/-- **Elimination solves positive definite systems.** -/
theorem PD.solve_spec {m : ℕ} {A : ℕ → ℕ → K} (h : PD m A) (b : ℕ → K) :
    ∀ i < m, ∑ j ∈ range m, A i j * solve m A b j = b i :=
  Solve.solve_spec m A b fun k hk => (h.pivot_pos k hk).ne'

end Ordered

/-! ### Operation count -/

/-- Field operations of `solve m` (a division counts as `inv` + `mul`, i.e. 2):
the step on a size-`m+1` table writes `m²` Schur entries (mul, inv, mul, sub: 4 each), `m`
right-side entries (4 each), and back-substitutes one unknown (`m` mul, `m` add, sub, inv,
mul: `2m + 3`). -/
def elimOps : ℕ → ℕ
  | 0 => 0
  | m + 1 => elimOps m + 4 * m * m + 6 * m + 3

theorem elimOps_le : ∀ m, elimOps m ≤ 2 * (m + 1) ^ 3
  | 0 => by simp [elimOps]
  | m + 1 => by
    have := elimOps_le m
    simp only [elimOps]
    nlinarith

end Selector.Solve
