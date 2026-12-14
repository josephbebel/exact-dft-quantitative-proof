import Submission.Selector.Band
import Submission.Selector.Rounding

/-!
# The selector mask from the fractional allocation hypothesis

Composition of `roundingStatement` (fractional → integral), `cube_of_intAllocation` (integral →
difference cube in the band) and `selector_mask` (cubes → rational row rank → antisymmetric
mask).
-/

namespace Selector

open Finset

/-- **Main theorem.** Block length `n = 2^j - 1`, `d` blocks of which the first `d' ≤ d` are
retained, per-block order `ord` with prefix intervals `[start k, start k + k]`, a lower set `I`
of order vectors in `[0,n]^d`. Physical weights `w` (`|w_i| ≤ 1`) are `η`-close to `W t` on the
retained sites. If `AllocationHyp` holds for the demands `k_i / n` of every `k ∈ I` (error budget
`E`, lists of length `≤ maxLen`), and the band half-width `β` satisfies
`(n W E + η d' n + d' (4d'+1)^maxLen + n (d - d'))/2 + ∑|w_i|/2 ≤ β`, then every weight function
`x₀` on count types can be modified inside the band `|∑ w_i (u_i - n/2)| ≤ β` so that the mask
vanishes at every selected odd difference type, is unchanged at every even type, and
complementary sums `x(u) + x(n-u)` are preserved. -/
theorem selector_mask_of_allocationHyp {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (ord start : ℕ → ℕ)
    (hord : ∀ k ≤ 2 ^ j - 1, ord k ≤ 2 ^ j - 1)
    (hstart : ∀ k ≤ 2 ^ j - 1, start k + k ≤ 2 ^ j - 1)
    (hprefix : ∀ k ≤ 2 ^ j - 1, ∀ h, start k ≤ h → h ≤ start k + k → ∃ k' ≤ k, ord k' = h)
    (I : Finset (Fin d → ℕ)) (hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I)
    (hIbox : ∀ k ∈ I, ∀ i, k i ≤ 2 ^ j - 1)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k ∈ I, AllocationHyp d' layer t
      (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    ∃ x : (Fin d → ℕ) → ℚ,
      (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ k ∈ I, Odd (∑ i, ord (k i)) →
        typeMask (2 ^ j - 1) x (fun i => ord (k i)) = 0) :=
  selector_mask_of_intAllocation j ord start hord hstart hprefix I
    (fun i => if h : i.val < d' then layer ⟨i.val, h⟩ else 0) w _ β hIlow hIbox
    (fun k hk => roundingStatement d d' (2 ^ j - 1) hd layer t w k E W η maxLen
      (hIbox k hk) hW hw1 hη (halloc k hk)) hβ x₀

end Selector
