import Submission.Selector.SolveElim

set_option autoImplicit false

/-! # The Gram system

A rectangular system `M c = t` with `a` rows and `b` columns (tables `ℕ → ℕ → K` read below `a`,
`b`) is solved by `c₀ = Mᵀ y`, where `G y = t`, `G = M Mᵀ`, and `y` is computed by elimination
without pivoting (`solve`). The definitions only need `[Field K]`; the correctness results need an
ordered field (`[LinearOrder K] [IsStrictOrderedRing K]`).

* `gram_PD`: over an ordered field, independent rows make `G` positive definite, so every pivot is
  positive (`PD.pivot_pos`, `PD.solve_spec`).
* `gramSolve_spec`: over an ordered field, for independent rows,
  `∑_{c<b} M(r,c) c₀(c) = t(r)` for `r < a`.
* `gramSolve_map`: field homomorphisms commute with `gramSolve`. The system is solved over `ℚ`
  and its result transported to `ℂ` (with `solve_map`, `pivot_map` of `SolveElim`).
* `gramOps`, `gramOps_le`: field operations of the whole solve, `≤ 2a²b + 2(a+1)³ + 2ab`.
-/

namespace Selector.Solve

open Finset

variable {K : Type*} [Field K]

/-- The Gram table `G(r,s) = ∑_{c<b} M(r,c) M(s,c)`. -/
def gram (b : ℕ) (M : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun r s => ∑ c ∈ range b, M r c * M s c

/-- Linearly independent rows (`a` rows, `b` columns): only the zero combination vanishes on
every column. -/
def RowsIndep (a b : ℕ) (M : ℕ → ℕ → K) : Prop :=
  ∀ v : ℕ → K, (∀ c < b, ∑ r ∈ range a, v r * M r c = 0) → ∀ r < a, v r = 0

/-- `c₀(c) = ∑_{r<a} M(r,c) y(r)` with `y = solve a (gram b M) t`, i.e. `c₀ = Mᵀ G⁻¹ t` when the
pivots are nonzero. It solves `M c₀ = t` for independent rows over an ordered field
(`gramSolve_spec`). -/
def gramSolve (a b : ℕ) (M : ℕ → ℕ → K) (t : ℕ → K) : ℕ → K :=
  fun c => ∑ r ∈ range a, M r c * solve a (gram b M) t r

theorem qf_gram (a b : ℕ) (M : ℕ → ℕ → K) (v : ℕ → K) :
    ∑ r ∈ range a, ∑ s ∈ range a, v r * gram b M r s * v s =
      ∑ c ∈ range b, (∑ r ∈ range a, v r * M r c) ^ 2 := by
  have lhs : ∑ r ∈ range a, ∑ s ∈ range a, v r * gram b M r s * v s =
      ∑ r ∈ range a, ∑ s ∈ range a, ∑ c ∈ range b, v r * M r c * (v s * M s c) := by
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    simp only [gram, mul_sum, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  have rhs : ∑ c ∈ range b, (∑ r ∈ range a, v r * M r c) ^ 2 =
      ∑ c ∈ range b, ∑ r ∈ range a, ∑ s ∈ range a, v r * M r c * (v s * M s c) := by
    refine sum_congr rfl fun c _ => ?_
    rw [sq, sum_mul_sum]
  rw [lhs, rhs]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The Gram table of independent rows is positive definite.** -/
theorem gram_PD {a b : ℕ} {M : ℕ → ℕ → K} (h : RowsIndep a b M) : PD a (gram b M) := by
  refine ⟨fun r _ s _ => ?_, fun v ⟨r, hr, hv⟩ => ?_⟩
  · simp only [gram]; exact sum_congr rfl fun c _ => mul_comm _ _
  · rw [qf, qf_gram]
    refine lt_of_le_of_ne (sum_nonneg fun c _ => sq_nonneg _) fun h0 => hv ?_
    refine h v (fun c hc => ?_) r hr
    have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp h0.symm c (mem_range.mpr hc)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- **`c₀ = Mᵀ G⁻¹ t` solves `M c₀ = t`** for independent rows over an ordered field. -/
theorem gramSolve_spec {a b : ℕ} {M : ℕ → ℕ → K} (h : RowsIndep a b M) (t : ℕ → K) :
    ∀ r < a, ∑ c ∈ range b, M r c * gramSolve a b M t c = t r := by
  intro r hr
  rw [← (gram_PD h).solve_spec t r hr]
  simp only [gramSolve, gram, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun c _ => by ring

end Ordered

/-- Field homomorphisms commute with the whole Gram solve. -/
theorem gramSolve_map {L : Type*} [Field L] (f : K →+* L) (a b : ℕ) (M : ℕ → ℕ → K)
    (t : ℕ → K) :
    gramSolve a b (fun r c => f (M r c)) (fun r => f (t r)) = fun c => f (gramSolve a b M t c) := by
  have hg : gram b (fun r c => f (M r c)) = fun r s => f (gram b M r s) := by
    funext r s; simp [gram, map_sum, map_mul]
  funext c
  simp only [gramSolve, hg, solve_map, map_sum, map_mul]

/-- Field operations of `gramSolve`: the Gram table (`a²` entries of `b` mul + `b` add), the
elimination (`elimOps a`), and `Mᵀ y` (`b` entries of `a` mul + `a` add). -/
def gramOps (a b : ℕ) : ℕ := 2 * a * a * b + elimOps a + 2 * a * b

theorem gramOps_le (a b : ℕ) : gramOps a b ≤ 2 * a * a * b + 2 * (a + 1) ^ 3 + 2 * a * b := by
  have := elimOps_le a
  unfold gramOps; omega

end Selector.Solve
