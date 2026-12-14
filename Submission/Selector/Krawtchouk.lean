import Mathlib
import Submission.Selector.Lucas

/-!
# Krawtchouk columns, complement sign and the signed binomial box sum

Single block of length `n`. The Krawtchouk polynomial of a difference count `h` is
`(1 - X)^h (1 + X)^(n - h)`; its coefficient at `X^u` is the sum of the characters of the
count-`u` subsets at a difference of count `h`.

* `kraw_coeff_complement`: the complementary column `n - u` differs by `(-1)^h`.
* `box_sum`: for `l + k ≤ n`, the signed sum `∑_{j ≤ k} (-1)^j C(k,j) K_{l+j}` equals
  `2^k · boxPoly n l k`, where `boxPoly n l k = X^k (1-X)^l (1+X)^(n-l-k)`.
* `boxPoly_coeff_mod_two`: after factoring out `2^k`, the coefficient of `boxPoly n l k` at `u` is
  congruent to `C(u,k)` mod 2, for `n = 2^j - 1`, `l + k ≤ n` and `u ≤ n`.
-/

namespace Selector

open Polynomial Finset

/-- The Krawtchouk generating polynomial `(1 - X)^h (1 + X)^(n - h)` over `ℤ`. -/
noncomputable def kraw (n h : ℕ) : ℤ[X] := (1 - X) ^ h * (1 + X) ^ (n - h)

/-- The reduced row polynomial `X^k (1 - X)^l (1 + X)^(n - l - k)`. -/
noncomputable def boxPoly (n l k : ℕ) : ℤ[X] := X ^ k * (1 - X) ^ l * (1 + X) ^ (n - l - k)

theorem box_sum (n l k : ℕ) (hlk : l + k ≤ n) :
    ∑ j ∈ range (k + 1), ((-1) ^ j * (k.choose j : ℤ[X])) * kraw n (l + j) =
      2 ^ k * boxPoly n l k := by
  have key : ∀ j ∈ range (k + 1), ((-1) ^ j * (k.choose j : ℤ[X])) * kraw n (l + j) =
      ((1 - X) ^ l * (1 + X) ^ (n - l - k)) *
        ((-(1 - X)) ^ j * (1 + X) ^ (k - j) * (k.choose j : ℤ[X])) := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    unfold kraw
    have e : n - (l + j) = (n - l - k) + (k - j) := by omega
    have hneg : (-(1 - X : ℤ[X])) ^ j = (-1) ^ j * (1 - X) ^ j := neg_pow _ _
    rw [e, pow_add, pow_add, hneg]
    ring
  rw [sum_congr rfl key, ← mul_sum, ← add_pow]
  unfold boxPoly
  have : (-(1 - X) + (1 + X) : ℤ[X]) = 2 * X := by ring
  rw [this, mul_pow]
  ring

/-- `reflect` of a power. -/
theorem reflect_pow_of_natDegree_le {R : Type*} [CommSemiring R] (p : R[X]) (e : ℕ)
    (hp : p.natDegree ≤ e) : ∀ c : ℕ, reflect (c * e) (p ^ c) = (reflect e p) ^ c
  | 0 => by simp [reflect_one]
  | c + 1 => by
    have hdeg : (p ^ c).natDegree ≤ c * e :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left c hp)
    rw [pow_succ, pow_succ, ← reflect_pow_of_natDegree_le p e hp c, add_mul, one_mul]
    exact reflect_mul _ _ hdeg hp

theorem reflect_kraw (n h : ℕ) (hh : h ≤ n) :
    reflect n (kraw n h) = (-1) ^ h * kraw n h := by
  unfold kraw
  have d1 : ((1 : ℤ[X]) - X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_; simp
  have d2 : ((1 : ℤ[X]) + X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_; simp
  have hn : h * 1 + (n - h) * 1 = n := by omega
  have e1 : ((1 - X : ℤ[X]) ^ h).natDegree ≤ h * 1 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left h d1)
  have e2 : ((1 + X : ℤ[X]) ^ (n - h)).natDegree ≤ (n - h) * 1 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ d2)
  have hm := reflect_mul _ _ e1 e2
  rw [hn] at hm
  rw [hm, reflect_pow_of_natDegree_le _ 1 d1, reflect_pow_of_natDegree_le _ 1 d2,
    reflect_sub, reflect_add, reflect_one, reflect_one_X]
  have : ((X : ℤ[X]) ^ 1 - 1) = (-1) * (1 - X) := by ring
  rw [this, mul_pow, pow_one, add_comm (X : ℤ[X]) 1]
  ring

/-- The complementary column: the coefficient at `n - u` is `(-1)^h` times that at `u`. -/
theorem kraw_coeff_complement (n h u : ℕ) (hh : h ≤ n) (hu : u ≤ n) :
    (kraw n h).coeff (n - u) = (-1) ^ h * (kraw n h).coeff u := by
  have := congrArg (fun p => p.coeff u) (reflect_kraw n h hh)
  simp only [coeff_reflect, revAt_le hu] at this
  rw [this]
  have : ((-1 : ℤ[X]) ^ h) = C ((-1) ^ h) := by simp
  rw [this, coeff_C_mul]

/-- Modulo two, `boxPoly n l k` reduces to `X^k (1+X)^(n-k)`. -/
theorem map_boxPoly (n l k : ℕ) (hlk : l + k ≤ n) :
    (boxPoly n l k).map (Int.castRingHom (ZMod 2)) = X ^ k * (1 + X) ^ (n - k) := by
  unfold boxPoly
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, map_X]
  have h1 : ((1 : (ZMod 2)[X]) - X) = 1 + X := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  have e : n - k = l + (n - l - k) := by omega
  rw [h1, e, pow_add]
  ring

/-- Modulo two the coefficient of `boxPoly n l k` at `u ≤ n` is `C(u,k)` when `n = 2^j - 1`. -/
theorem boxPoly_coeff_mod_two (j l k u : ℕ) (hlk : l + k ≤ 2 ^ j - 1) (hu : u ≤ 2 ^ j - 1) :
    (((boxPoly (2 ^ j - 1) l k).coeff u : ℤ) : ZMod 2) = (u.choose k : ZMod 2) := by
  have := congrArg (fun p => p.coeff u) (map_boxPoly (2 ^ j - 1) l k hlk)
  simp only [coeff_map] at this
  rw [eq_intCast] at this
  rw [this]
  exact coeff_X_pow_mul_one_add_X_pow_zmod2 j k u (by omega) hu

end Selector
