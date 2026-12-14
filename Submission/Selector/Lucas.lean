import Mathlib

/-!
# Pascal parity for block lengths `n = 2^j - 1`

For `n = 2^j - 1` and `k, u ≤ n`, `C(n - k, n - u) ≡ C(u, k) (mod 2)`
(interpolation.md, "One binomial identity": digitwise inclusion on complements).
Consequently, in `(ZMod 2)[X]`, the coefficient of `X^u` in `X^k (1+X)^(n-k)` is `C(u,k)`.
-/

namespace Selector

open Polynomial

theorem choose_complement_modEq_two (j : ℕ) :
    ∀ k u : ℕ, k ≤ 2 ^ j - 1 → u ≤ 2 ^ j - 1 →
      (2 ^ j - 1 - k).choose (2 ^ j - 1 - u) ≡ u.choose k [MOD 2] := by
  induction j with
  | zero =>
    intro k u hk hu
    simp at hk hu
    subst hk; subst hu
    rfl
  | succ j ih =>
    intro k u hk hu
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (j + 1) - 1 - k) (k := 2 ^ (j + 1) - 1 - u) (p := 2)
    have hR := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := u) (k := k) (p := 2)
    have ha2 : (2 ^ (j + 1) - 1 - k) / 2 = 2 ^ j - 1 - k / 2 := by omega
    have hb2 : (2 ^ (j + 1) - 1 - u) / 2 = 2 ^ j - 1 - u / 2 := by omega
    have ha1 : (2 ^ (j + 1) - 1 - k) % 2 = 1 - k % 2 := by omega
    have hb1 : (2 ^ (j + 1) - 1 - u) % 2 = 1 - u % 2 := by omega
    rw [ha2, hb2, ha1, hb1] at hL
    have hih := ih (k / 2) (u / 2) (by omega) (by omega)
    have hbit : (1 - k % 2).choose (1 - u % 2) = (u % 2).choose (k % 2) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one u with h' | h' <;> simp [h, h']
    rw [hbit] at hL
    exact hL.trans ((Nat.ModEq.mul_left _ hih).trans hR.symm)

/-- In `(ZMod 2)[X]`, for `n = 2^j - 1` and `k, u ≤ n`, the coefficient of `X^u` in
`X^k (1+X)^(n-k)` is `C(u, k)`. -/
theorem coeff_X_pow_mul_one_add_X_pow_zmod2 (j k u : ℕ) (hk : k ≤ 2 ^ j - 1)
    (hu : u ≤ 2 ^ j - 1) :
    ((X ^ k * (1 + X) ^ (2 ^ j - 1 - k) : (ZMod 2)[X])).coeff u = (u.choose k : ZMod 2) := by
  rw [coeff_X_pow_mul', coeff_one_add_X_pow]
  split_ifs with h
  · have hs : (2 ^ j - 1 - k).choose (u - k) = (2 ^ j - 1 - k).choose (2 ^ j - 1 - u) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hs]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (choose_complement_modEq_two j k u hk hu)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end Selector
