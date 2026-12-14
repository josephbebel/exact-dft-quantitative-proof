import Submission.Multiscale.PlanStageSpectraValue

set_option autoImplicit false

/-! # Charged coefficients and mask values from a scalar weight table

The charged and spectra stages read the shape weight `x` only through a scalar table over
the `2^L` position sets. The weight may be any rational function of the set (the lighter-half
weight `ChargedMask.half`, or the selector's solved weight); no test on the scalars is
needed:

* `walsh_zero`: the butterfly read at index `0` is the sum of its input tape, so scalar
  sums over the `2^L` sets are one butterfly;
* `Pw_eq_tape` (spectra): `Pw x D = 2^{-(L-1)} · Ŵ[idx D]`, where `Ŵ` is the butterfly of the
  weight tape on high-bit-first words (the general form of `Multiscale.PlanStageSpectra.P_eq`);
* the charged form (`Cube.PlanStageCharged.coeffw_eq_tape`, in `PlanStageChargedMath`):
  `coeffw x (setL n) = 2^{-(L-1)} · 2^{|n|} · Σ_u x(setL u) · s(n,u)`, with the word-decided sign
  `s(n,u) = [setL n ⊆ setL u]·(−1)^{|u|−|n|}`; that sum is the butterfly of the term tape at `0`
  (the general form of `coeff_setL`). -/

namespace Cube.PlanStageWeights
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale
open Multiscale.PlanStageSpectra (supp idxN supp_bijective sign_dot_ind idxN_eq pack_eq_sum omN totN ltW
  bit_cases)
open Multiscale.ChartDigits (wbit)
open AdaptiveDFT AdaptiveDFT.AdaptiveLinearCover AdaptiveDFT.AdaptiveSignedRoutingRAM.Butterfly

noncomputable section

/-! ## Sums as a butterfly at zero -/

theorem pack_zero (n : ℕ) : FlatLabelConvolutionRAM.pack n (0 : Bits (Fin n)) = 0 := by
  rw [pack_eq_sum]; simp

theorem sum_pack {β : Type*} [AddCommMonoid β] (n : ℕ) (g : ℕ → β) :
    ∑ u : Bits (Fin n), g (FlatLabelConvolutionRAM.pack n u) = ∑ x ∈ range (2 ^ n), g x := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (FlatLabelConvolutionRAM.packEquiv n) _ _ fun u => rfl

/-- **The butterfly at `0` is the sum of the tape.** -/
theorem walsh_zero (n : ℕ) (v : Tape ℂ) (hv : v.len = 2 ^ n * 1) :
    (iterLayers 1 v n).look 0 0 = ∑ x ∈ range (2 ^ n), v.look x 0 := by
  have h := FlatLabelConvolutionRAM.flat_walsh n 1 v hv 0 (by norm_num) 0
  rw [pack_zero, Nat.zero_mul, Nat.add_zero] at h
  rw [h]
  unfold AdaptiveLinearCover.walsh
  have hc : ∀ u : Bits (Fin n), AdaptiveLinearCover.chi 0 u = 1 := fun u => by
    simp [AdaptiveLinearCover.chi, AdaptiveLinearCover.dot, AdaptiveLinearCover.sign]
  simp only [hc, one_mul, Nat.mul_one, Nat.add_zero]
  exact sum_pack n fun x => v.look x 0

/-! ## Spectra: the mask value from the weight tape -/

/-- The weight tape on high-bit-first words. -/
def wtTape (L : ℕ) (wt : ℕ → ℂ) : Tape ℂ := Tape.tab (2 ^ L) wt

theorem wtTape_len (L : ℕ) (wt : ℕ → ℂ) : (wtTape L wt).len = 2 ^ L * 1 := by
  rw [mul_one]; rfl

/-- **The weighted mask from any weight tape** (spectra stage): if the tape holds `x(supp u)`
at the high-bit-first word of `u`, then `Pw x D = 2^{-(L-1)} · Ŵ[idx D]`. -/
theorem Pw_eq_tape {L : ℕ} (x : Finset (Fin L) → ℚ) (wt : ℕ → ℂ)
    (hwt : ∀ u : Bits (Fin L), wt (FlatLabelConvolutionRAM.pack L u) = ((x (supp u) : ℚ) : ℂ))
    (D : Finset (Fin L)) :
    ((ChargedMask.Pw x D : ℚ) : ℂ) =
      ((2 : ℂ) ^ (L - 1))⁻¹ *
        (iterLayers 1 (wtTape L wt) L).look (idxN L (PlannerSpec.maskCode D)) 0 := by
  rw [idxN_eq, ← Nat.mul_one (FlatLabelConvolutionRAM.pack L (PlanStageSpectra.ind D)),
    ← Nat.add_zero (_ * 1),
    FlatLabelConvolutionRAM.flat_walsh L 1 _ (wtTape_len _ _) 0 (by norm_num)]
  unfold ChargedMask.Pw AdaptiveLinearCover.walsh AdaptiveLinearCover.chi ChargedMask.chi
  push_cast
  rw [inv_pow]
  congr 1
  refine (Fintype.sum_bijective supp (supp_bijective L) _ _ fun u => ?_).symm
  have hl := FlatLabelConvolutionRAM.pack_lt L u
  simp only [Nat.mul_one, Nat.add_zero, wtTape, Tape.look_tab, hl, ite_true, hwt]
  rw [sign_dot_ind]
  ring

/-! ## The split-tie weight on high-bit-first words -/

/-- Twice the split-tie weight of the set with high-bit-first word `x`:
`2·[2ω < Ω] + [2ω = Ω]` (`ChargedMask.half2`). -/
def h2W (L x : ℕ) (rr : ℕ → ℕ) : ℕ :=
  2 * ltW (2 * omN L x rr) (totN L rr) +
    (1 - ltW (2 * omN L x rr) (totN L rr)) * (1 - ltW (totN L rr) (2 * omN L x rr))

theorem h2W_le (L x : ℕ) (rr : ℕ → ℕ) : h2W L x rr ≤ 2 := by
  unfold h2W ltW; split_ifs <;> omega

theorem omN_pack {S : Shape} (rr : ℕ → ℕ) (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩)
    (u : Bits (Fin S.L)) :
    omN S.L (FlatLabelConvolutionRAM.pack S.L u) rr = ChargedMask.omega S.r (supp u) := by
  unfold omN ChargedMask.omega supp
  rw [← Fin.sum_univ_eq_sum_range
    (fun p => wbit (FlatLabelConvolutionRAM.pack S.L u) (S.L - 1 - p) * rr p), sum_filter]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [Multiscale.PlanStageSpectra.pack_wbit, hr p.val p.isLt]
  rcases PlanStageSpectra.bit_cases (u p) with h | h
  · simp [h]
  · simp only [h, ne_eq, one_ne_zero, not_false_eq_true, if_true]
    exact one_mul _

theorem totN_eq {S : Shape} (rr : ℕ → ℕ) (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩) :
    totN S.L rr = ChargedMask.omega S.r univ := by
  unfold totN ChargedMask.omega
  rw [← Fin.sum_univ_eq_sum_range rr]
  exact Fintype.sum_congr _ _ fun p => hr p.val p.isLt

theorem h2W_pack {S : Shape} (rr : ℕ → ℕ) (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩)
    (u : Bits (Fin S.L)) :
    h2W S.L (FlatLabelConvolutionRAM.pack S.L u) rr = ChargedMask.half2 S.r (supp u) := by
  unfold h2W ChargedMask.half2 ltW
  rw [omN_pack rr hr, totN_eq rr hr]
  split_ifs <;> omega

end

end Cube.PlanStageWeights
