import Submission.Selector.PriceFacts

/-!
# `LayerBound` from a checked certificate (final assembly, parametric)

`layerBound_of_cert`: for any layer count `K`, any grid lower bound `Nmin ≥ 6`, any Lipschitz
bound `λmax`, any `ε` with `0 < ε ≤ 1` and `λmax / Nmin ≤ ε`, any `γmin ≤ 1.653`, and any rate
`ρ` with
\[ \rho + \varepsilon/1.653 + 2/N_{\min} < R, \]
a certificate with rate `R` (every shift case checked by `checkCase`, the common rows by
`checkCommon`, tariffs certified) proves `LayerBound K Nmin a₋ a₊ λmax γmin ρ`.

The three losses against the certified rate `R`:
* `2/N` per layer: the growth terms lose at most one site and the `z` terms two
  (`rowLoss_le`, weights sum to at most one); it vanishes as `N → ∞`;
* `ε/γ`: passing from the modified prices `(1-ε) q + ε` back to `q`; any `ε ≥ λ/N` works,
  so it vanishes as `λ/N → 0`;
* the link excess `∑_j (u_j - ρ w_j)_+` is paid exactly inside `R` (`certRate`) and does not
  vanish: it is a property of the fixed rows.
-/

namespace Selector

open Finset

theorem sum_Ico_eq_sum_fin (α : ℤ) (N : ℕ) (f : ℤ → ℝ) :
    ∑ X ∈ Ico α (α + N), f X = ∑ j : Fin N, f (α + (j : ℕ)) := by
  symm
  apply Finset.sum_bij (fun (j : Fin N) _ => α + ((j : ℕ) : ℤ))
  · intro j _; rw [mem_Ico]; have := j.2; omega
  · intro j1 _ j2 _ h; ext; simp only [add_right_inj, Nat.cast_inj] at h; exact h
  · intro X hX
    rw [mem_Ico] at hX
    exact ⟨⟨(X - α).toNat, by omega⟩, mem_univ _, by simp only; omega⟩
  · intro j _; rfl

set_option maxHeartbeats 1000000 in
/-- **The parametric layer bound.** -/
theorem layerBound_of_cert {K Nmin : ℕ} {lamMax γmin ρ ε : ℝ} (tarOf : ℕ → List ℚ)
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) (R : ℚ)
    (hcase : ∀ c ≤ 7, ∃ d, checkCase tarOf c d R = true)
    (hcom : ∃ r5 r6 r7, checkCommon tarOf r5 r6 r7 R = true)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hNmin : 6 ≤ Nmin) (hlip : lamMax / Nmin ≤ ε)
    (hγ : γmin ≤ 1653 / 1000) (hρ : ρ + ε / (1653 / 1000) + 2 / Nmin < R) :
    LayerBound K Nmin aMinus aPlus lamMax γmin ρ := by
  intro N a lam q hNN hEven ⟨m, hm⟩ haLo haHi hlam0 hlam hax hK1 ⟨j0, hj0, hjK⟩ n hn
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNminr : (6 : ℝ) ≤ Nmin := by exact_mod_cast hNmin
  have hNNr : (Nmin : ℝ) ≤ N := by exact_mod_cast hNN
  set α : ℤ := 2 * m with hαdef
  have hα : a * N = α := by rw [hm, hαdef]; push_cast; ring
  have hαr : (α : ℝ) = a * N := hα.symm
  have haM : (aMinus : ℝ) ≤ a := haLo
  have haP : a ≤ (aPlus : ℝ) := haHi
  have hlip' : (1 - ε) * lam / N ≤ ε := by
    have h1 : lam / N ≤ lamMax / Nmin := by
      rw [div_le_div_iff₀ hNr (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hlam.le (Nat.cast_nonneg (α := ℝ) Nmin),
        mul_le_mul_of_nonneg_left hNNr (show (0 : ℝ) ≤ lamMax by linarith)]
    have h2 : (1 - ε) * lam / N ≤ lam / N := by
      apply div_le_div_of_nonneg_right _ hNr.le; nlinarith
    linarith
  -- the common shift
  have h2aN : 2 ≤ a * N := by
    have : (aMinus : ℝ) = 341786 / 1000000 := by norm_num [aMinus]
    nlinarith
  obtain ⟨T, ⟨z, hz⟩, hT0, h2T, -, hTq⟩ :=
    exists_common_shift hax hlam0 hN ⟨α, hα⟩ h2aN hjK
  have hzT : (z : ℝ) / N = T := by rw [← hz]; field_simp
  have hτ0 : 0 < z := by
    have : (0 : ℝ) < z := by rw [← hz]; positivity
    exact_mod_cast this
  have hτ1 : 2 * z ≤ N + α := by
    have h1 : 2 * (z : ℝ) ≤ α + j0 := by
      have := mul_le_mul_of_nonneg_right h2T hNr.le
      rw [add_mul, div_mul_cancel₀ _ hNr.ne', hα] at this
      linarith
    have : (j0 : ℝ) ≤ N := by exact_mod_cast hj0.le
    have : (2 * z : ℝ) ≤ N + α := by linarith
    exact_mod_cast this
  have hTQ : ∀ r, 1 / 2 ≤ modPrice ε (q r) ((z : ℝ) / N) := by
    intro r
    rw [hzT]
    simp only [modPrice]
    have h1 : (1 - ε) * (1 / 2 - lam / (2 * N)) ≤ (1 - ε) * q r T :=
      mul_le_mul_of_nonneg_left (hTq r) (by linarith)
    have h2 : (1 - ε) * (lam / (2 * N)) = (1 - ε) * lam / N / 2 := by field_simp
    nlinarith
  -- the shift case
  obtain ⟨c, hc7, hcL, hcR⟩ := exists_case hT0 (by
    have : (j0 : ℝ) / N < 1 := by rw [div_lt_one hNr]; exact_mod_cast hj0
    linarith)
  have hcL' : (cutL c : ℝ) * N < z := by
    rw [← hz]; exact mul_lt_mul_of_pos_right hcL hNr
  have hcR' : (z : ℝ) ≤ (cutR c : ℝ) * N := by
    rw [← hz]; exact mul_le_mul_of_nonneg_right hcR hNr.le
  have hNe : ∃ M : ℤ, (N : ℤ) = 2 * M := by
    obtain ⟨M, hM⟩ := hEven; exact ⟨M, by rw [hM]; push_cast; ring⟩
  have hK1' : ∀ X ∈ Ico α (α + N), q K ((X : ℝ) / N) ≤ 1 := by
    intro X hX
    rw [mem_Ico] at hX
    have := hK1 (X - α).toNat (by omega)
    have e : a + (((X - α).toNat : ℕ) : ℝ) / N = (X : ℝ) / N := by
      have : (((X - α).toNat : ℕ) : ℝ) = (X : ℝ) - α := by
        have : (((X - α).toNat : ℕ) : ℤ) = X - α := by omega
        exact_mod_cast this
      rw [this, hαr]; field_simp; ring
    rwa [e] at this
  have hset : CaseSetting N α z (modPrice ε (q K)) (fun r => modPrice ε (q r))
      (fun r => secOf N α (modPrice ε (q r))) c K :=
    ⟨fun r _ hrK => layerFacts_of hax hN hNe hα ⟨m, rfl⟩ haM haP hε0 hε1 hlip' hK1' hTQ hτ0 hτ1
      hc7 hcL' hcR' hrK⟩
  obtain ⟨d, hd⟩ := hcase c hc7
  obtain ⟨r5, r6, r7, hc⟩ := hcom
  obtain ⟨γ, hγ0, hγ1, hgood⟩ := case_good hset hn htc hd hc
  have hγr : (1653 : ℝ) / 1000 ≤ (γ : ℝ) / 1000 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); exact_mod_cast hγ0
  refine ⟨(γ : ℝ) / 1000, le_trans hγ hγr, fun r hr1 hrK k hk => ?_⟩
  set Q := modPrice ε (q r) with hQ
  set γr : ℝ := (γ : ℝ) / 1000 with hγrdef
  have hγpos : 0 < γr := lt_of_lt_of_le (by norm_num) hγr
  let k' : ℤ → ℕ := fun X => if h : (X - α).toNat < N then k ⟨(X - α).toNat, h⟩ else 0
  have hk' : ∀ X, k' X ≤ n := by
    intro X; dsimp only [k']; split_ifs with h
    · exact hk _
    · exact Nat.zero_le _
  have hmain : (N : ℝ) * R - 2 ≤ ∑ j : Fin N, (orderEntropy n (k' (α + ((j : ℕ) : ℤ))) +
      (1 - 2 * (k' (α + ((j : ℕ) : ℤ)) : ℝ) / n) * (Q (((α + ((j : ℕ) : ℤ) : ℤ) : ℝ) / N) / γr)) := by
    have := hgood r hr1 hrK trivial k' hk'
    unfold layerSum at this
    rw [sum_Ico_eq_sum_fin] at this
    exact this
  have hkk : ∀ j : Fin N, k' (α + ((j : ℕ) : ℤ)) = k j := by
    intro j
    simp only [k']
    have : (α + ((j : ℕ) : ℤ) - α).toNat = (j : ℕ) := by omega
    rw [dif_pos (by rw [this]; exact j.2)]
    congr 1; ext; exact this
  have hpt : ∀ j : Fin N, (((α + ((j : ℕ) : ℤ) : ℤ) : ℝ) / N) = a + ((j : ℕ) : ℝ) / N := by
    intro j; push_cast; rw [hαr]; field_simp
  -- per-site comparison of `Q` with `q`
  have hsite : ∀ j : Fin N,
      orderEntropy n (k' (α + ((j : ℕ) : ℤ))) +
          (1 - 2 * (k' (α + ((j : ℕ) : ℤ)) : ℝ) / n) * (Q (((α + ((j : ℕ) : ℤ) : ℤ) : ℝ) / N) / γr)
        - ε / γr ≤
      orderEntropy n (k j) + (1 - 2 * (k j : ℝ) / n) * q r (a + ((j : ℕ) : ℝ) / N) / γr := by
    intro j
    rw [hkk, hpt]
    set y := a + ((j : ℕ) : ℝ) / N
    have hq0 := hax.nonneg r y
    have hq1 : q r y ≤ 1 := by
      have := hax.mono r K hrK y
      have := hK1 j j.2
      linarith
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn : (k j : ℝ) ≤ n := by exact_mod_cast hk j
    have hc1 : |1 - 2 * (k j : ℝ) / n| ≤ 1 := by
      rw [abs_le]; constructor
      · have : 2 * (k j : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hnr]; linarith
        linarith
      · have : 0 ≤ 2 * (k j : ℝ) / n := by positivity
        linarith
    have hdiff : |Q y - q r y| ≤ ε := by
      simp only [hQ, modPrice]
      rw [show (1 - ε) * q r y + ε - q r y = ε * (1 - q r y) by ring,
        abs_of_nonneg (mul_nonneg hε0.le (by linarith))]
      exact mul_le_of_le_one_right hε0.le (by linarith)
    have key : |(1 - 2 * (k j : ℝ) / n) * (Q y / γr) - (1 - 2 * (k j : ℝ) / n) * q r y / γr| ≤ ε / γr := by
      rw [show (1 - 2 * (k j : ℝ) / n) * (Q y / γr) - (1 - 2 * (k j : ℝ) / n) * q r y / γr =
        (1 - 2 * (k j : ℝ) / n) * (Q y - q r y) / γr by ring, abs_div, abs_mul,
        abs_of_pos hγpos]
      apply div_le_div_of_nonneg_right _ hγpos.le
      calc |1 - 2 * (k j : ℝ) / n| * |Q y - q r y| ≤ 1 * ε :=
            mul_le_mul hc1 hdiff (abs_nonneg _) (by norm_num)
        _ = ε := one_mul ε
    have := (abs_le.mp key).2
    linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin N))) => hsite j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  -- the rate
  have hεγ : ε / γr ≤ ε / (1653 / 1000) := div_le_div_of_nonneg_left hε0.le (by norm_num) hγr
  have h2N : 2 / (N : ℝ) ≤ 2 / Nmin := div_le_div_of_nonneg_left (by norm_num) (by linarith) hNNr
  have hgap : (N : ℝ) * (ρ + ε / γr + 2 / N) < N * R := by
    apply mul_lt_mul_of_pos_left _ hNr; linarith
  have e2 : (N : ℝ) * (2 / N) = 2 := by field_simp
  have hfin : (N : ℝ) * ρ < N * R - 2 - N * (ε / γr) := by
    rw [mul_add, mul_add, e2] at hgap; linarith
  calc (N : ℝ) * ρ < N * R - 2 - N * (ε / γr) := hfin
    _ ≤ _ := by linarith

end Selector
