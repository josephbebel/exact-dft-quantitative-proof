import Submission.Selector.PriceLattice
import Submission.Selector.Final

/-!
# From the layer bound to `EntropyStatement`

This file assembles the price argument of `research/integer_path_review/entropy.md` (sections
"Dual problem and lattice" and "A single telescoping sum"), in the form used for the shared
150-row certificate (`research/dft_path_review/shared.md`, section 4):

* a failed allocation gives prices (`exists_prices_layerPrice`);
* normalized by `M = max_G q_K`, the layer prices satisfy `PriceAxioms` with `λ δ < 1`;
* the telescoping sum gives `∑_i (1 - 2x_i) q_{r(i)}(t_i) < N`;
* summing the per-layer bound `LayerBound` (boost.md eq. (2), with a common multiplier
  `γ ≥ γmin`) over the `K` layers forces
  `∑_i e_{k_i} > d (1 - 2K/D)(ρ - 1/(K γmin)) ≥ θ d ln 2`, contradicting the hypothesis.

`LayerBound` is the remaining certificate obligation. It quantifies over *abstract* price
families satisfying `PriceAxioms`, so it does not mention lists, sites or allocations.
-/

namespace Selector

open Finset

/-- The properties of the layer prices `q_r` used by the price certificate (entropy.md,
"Dual problem and lattice", and boost.md "Setup"): nonnegative, `q_r(0) = 0`,
`q_r(y) ≤ λ|y|`, even, subadditive, `λ`-Lipschitz, nondecreasing in `r`, and
`q_K(2y) ≤ 2 q_0(y)`. -/
structure PriceAxioms (K : ℕ) (lam : ℝ) (q : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ r y, 0 ≤ q r y
  zero : ∀ r, q r 0 = 0
  le_abs : ∀ r y, q r y ≤ lam * |y|
  even : ∀ r y, q r (-y) = q r y
  subadd : ∀ r y z, q r (y + z) ≤ q r y + q r z
  lipschitz : ∀ r y z, |q r y - q r z| ≤ lam * |y - z|
  mono : ∀ r r', r ≤ r' → ∀ y, q r y ≤ q r' y
  double : ∀ y, q K (2 * y) ≤ 2 * q 0 y

/-- **The remaining certificate obligation** (boost.md eq. (2) with a common multiplier, as
used in shared.md section 4). For every grid `G = {a + j/N : j < N}` with `N ≥ Nmin` even,
`aN` even, `a ∈ [aLo, aHi]`, every Lipschitz constant `0 ≤ λ < λmax` and every price family
satisfying `PriceAxioms` normalized by `max_G q_K = 1`, and every block length `n ≥ 1`, there
is a multiplier `γ ≥ γmin` such that in every layer `1 ≤ r ≤ K` and for every assignment of
orders `k_j ≤ n` to the grid points
`N ρ < ∑_{j<N} (e_{k_j} + (1 - 2k_j/n) q_r(a + j/N) / γ)`.

In the notes this is proved with the modified prices `Q = (1-ε)q + ε` and the bound
`R - 10⁻⁹ - 3/N`; passing back to `q` costs at most `ε/γ` per site, so
`ρ = R - 10⁻⁹ - 3/Nmin - ε/γmin` is the matching rate. -/
def LayerBound (K Nmin : ℕ) (aLo aHi lamMax γmin ρ : ℝ) : Prop :=
  ∀ (N : ℕ) (a lam : ℝ) (q : ℕ → ℝ → ℝ),
    Nmin ≤ N → Even N → (∃ m : ℤ, a * N = 2 * m) → aLo ≤ a → a ≤ aHi →
    0 ≤ lam → lam < lamMax → PriceAxioms K lam q →
    (∀ j < N, q K (a + (j : ℝ) / N) ≤ 1) → (∃ j < N, q K (a + (j : ℝ) / N) = 1) →
    ∀ n : ℕ, 1 ≤ n → ∃ γ, γmin ≤ γ ∧ ∀ r, 1 ≤ r → r ≤ K →
      ∀ k : Fin N → ℕ, (∀ j, k j ≤ n) →
        (N : ℝ) * ρ < ∑ j : Fin N, (orderEntropy n (k j) +
          (1 - 2 * (k j : ℝ) / n) * q r (a + (j : ℝ) / N) / γ)

/-! ### Small lemmas -/

theorem mass_le_three_pow (n h : ℕ) : mass n h ≤ 3 ^ n := by
  unfold mass
  by_cases hh : h ≤ n
  · have e := add_pow (2 : ℕ) 1 n
    simp only [Nat.cast_id, one_pow, mul_one] at e
    rw [show (2 : ℕ) + 1 = 3 from rfl] at e
    rw [e]
    exact Finset.single_le_sum (f := fun m => 2 ^ m * n.choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
  · push Not at hh
    simp [Nat.choose_eq_zero_of_lt hh]

theorem orderEntropy_nonneg {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    0 ≤ orderEntropy n k := by
  rw [orderEntropy_eq hn k hk]
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [neg_nonneg]
  apply Real.log_nonpos (by positivity)
  rw [div_le_one (by positivity)]
  exact_mod_cast mass_le_three_pow n _

theorem sum_range_mul_split (K N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (K * N), f i = ∑ j ∈ range N, ∑ r ∈ range K, f (K * j + r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The normalized layer prices satisfy `PriceAxioms`. -/
theorem priceAxioms_layerPrice {s : ℕ} (layer : Fin s → ℕ) (t c : Fin s → ℝ) {lam M : ℝ}
    (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (hM : 0 < M) (K : ℕ) :
    PriceAxioms K (lam / M) (fun r y => layerPrice layer t c lam r y / M) where
  nonneg r y := div_nonneg (layerPrice_nonneg layer t hc hlam r y) hM.le
  zero r := by simp [layerPrice_zero layer t hc hlam r]
  le_abs r y := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (layerPrice_le_abs layer t hc hlam r y) hM.le
  even r y := by simp only [layerPrice_neg layer t hc hlam r y]
  subadd r y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (layerPrice_add_le layer t hc hlam r y z) hM.le
  lipschitz r y z := by
    rw [← sub_div, abs_div, abs_of_pos hM, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (layerPrice_lipschitz layer t hc hlam r y z) hM.le
  mono r r' h y := div_le_div_of_nonneg_right (layerPrice_mono layer t hc hlam h y) hM.le
  double y := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (layerPrice_two_mul_le layer t hc hlam K y) hM.le

theorem lt_retained_add (K d : ℕ) (hK : 1 ≤ K) : d < retained K d + 2 * K := by
  unfold retained gridSize
  have h := Nat.div_add_mod d (2 * K)
  have h2 := Nat.mod_lt d (show 0 < 2 * K by omega)
  set m := d / (2 * K)
  have e : K * (2 * m) = 2 * K * m := by ring
  omega

theorem mul_sub_inv_eq {K N : ℝ} (ρ : ℝ) {γ : ℝ} (hK : K ≠ 0) (hγ : γ ≠ 0) :
    K * N * (ρ - 1 / (K * γ)) = K * N * ρ - N / γ := by
  field_simp

theorem mul_one_sub_le {d D K : ℝ} (hD0 : 0 < D) (hDd : D ≤ d) (hK : 0 ≤ K) :
    d * (1 - 2 * K / D) ≤ d - 2 * K := by
  have h1 : 1 ≤ d / D := by rw [le_div_iff₀ hD0]; linarith
  have e : d * (1 - 2 * K / D) = d - 2 * K * (d / D) := by field_simp
  rw [e]
  nlinarith

/-! ### The assembly -/

set_option maxHeartbeats 2000000 in
/-- **`EntropyStatement` from the layer bound.** Explicit hypotheses on the parameters:
`K ≥ 1`, `2K < D`, `δ > 0`, `θ ≥ 0`, `0 ≤ a* ≤ 1/2`, `1 ≤ Nmin ≤ gridSize K D`,
`aLo ≤ a* - 2/Nmin`, `a* ≤ aHi`, `γmin > 0` and the final inequality
`θ ln 2 ≤ (1 - 2K/D)(ρ - 1/(K γmin))`. -/
theorem entropyStatement_of_layerBound {K D Nmin : ℕ} {aStar cutoff δ aLo aHi γmin ρ : ℝ}
    (hK : 1 ≤ K) (hKD : 2 * K < D) (hδ : 0 < δ) (hcut : 0 ≤ cutoff)
    (ha0 : 0 ≤ aStar) (ha1 : aStar ≤ 1 / 2) (hNmin : 1 ≤ Nmin) (hNminD : Nmin ≤ gridSize K D)
    (haLo : aLo ≤ aStar - 2 / Nmin) (haHi : aStar ≤ aHi) (hγ : 0 < γmin)
    (hfinal : cutoff * Real.log 2 ≤ (1 - 2 * K / D) * (ρ - 1 / (K * γmin)))
    (hLB : LayerBound K Nmin aLo aHi (1 / δ) γmin ρ) :
    EntropyStatement K D aStar cutoff δ := by
  classical
  intro d n hd1 _ hn k hk hsum
  by_contra hfail
  -- the grid
  set N := gridSize K d with hNdef
  have hNmono : gridSize K D ≤ N := by
    simp only [hNdef, gridSize]
    exact Nat.mul_le_mul_left 2 (Nat.div_le_div_right hd1)
  have hN : Nmin ≤ N := hNminD.trans hNmono
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hdpos : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set fl : ℤ := ⌊(N : ℝ) * aStar / 2⌋ with hfl
  set a := gridStart N aStar with hadef
  have ha_eq : a = 2 * (fl : ℝ) / N := rfl
  have hfl0 : (0 : ℝ) ≤ fl := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  have hfl1 : (fl : ℝ) ≤ N * aStar / 2 := Int.floor_le _
  have hfl2 : (N : ℝ) * aStar / 2 - 1 < fl := Int.sub_one_lt_floor _
  have haNa : a * N = 2 * fl := by rw [ha_eq]; field_simp
  have ha0' : 0 ≤ a := by rw [ha_eq]; positivity
  have haS : a ≤ aStar := by
    rw [ha_eq, div_le_iff₀ hNr]; linarith
  have haL : aStar - 2 / N < a := by
    have h : aStar - 2 / N = (N * aStar - 2) / N := by field_simp
    rw [h, ha_eq]; exact div_lt_div_of_pos_right (by linarith) hNr
  have hNNmin : (2 : ℝ) / N ≤ 2 / Nmin := by
    apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hNmin)
    exact_mod_cast hN
  -- retained sites
  set d' := retained K d with hd'def
  have hd' : d' = K * N := rfl
  have hiK : ∀ i : Fin d', i.val / K < N := fun i =>
    Nat.div_lt_of_lt_mul (show i.val < K * N from i.2)
  set t := gridWeight K N a d' with htdef
  have ht_eq : ∀ i : Fin d', t i = a + ((i.val / K : ℕ) : ℝ) / N := fun i => rfl
  have ht : ∀ i : Fin d', t i = ((2 * fl + ((i.val / K : ℕ) : ℤ) : ℤ) : ℝ) / N := by
    intro i
    rw [ht_eq, ha_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]; ring
  have htb : ∀ i : Fin d', |t i| ≤ 3 / 2 := by
    intro i
    have h1 : ((i.val / K : ℕ) : ℝ) / N < 1 := by
      rw [div_lt_one hNr]; exact_mod_cast hiK i
    have h2 : 0 ≤ ((i.val / K : ℕ) : ℝ) / N := by positivity
    rw [ht_eq, abs_le]; constructor <;> linarith
  set kk : ℕ → ℕ := fun i => if h : i < d then k ⟨i, h⟩ else 0 with hkk
  have hkk_le : ∀ i, kk i ≤ n := by
    intro i; simp only [hkk]; split_ifs <;> simp [hk]
  set x : Fin d' → ℝ := fun i => (k (Fin.castLE (retained_le K d) i) : ℝ) / n with hxdef
  have hx_eq : ∀ i : Fin d', x i = (kk i.val : ℝ) / n := by
    intro i
    have : i.val < d := lt_of_lt_of_le i.2 (retained_le K d)
    simp only [hxdef, hkk, dif_pos this]
    rfl
  have hx0 : ∀ i, 0 ≤ x i := fun i => by rw [hx_eq]; positivity
  have hx1 : ∀ i, x i ≤ 1 := fun i => by
    rw [hx_eq, div_le_one hnr]; exact_mod_cast hkk_le _
  -- separation
  obtain ⟨c, lam, hc, hlam, hsep⟩ := exists_prices_layerPrice (gridLayer K d') t x (δ * d)
    hNpos _ ht htb hx0 hfail
  set q := layerPrice (gridLayer K d') t c lam with hqdef
  have hlayer : ∀ i : Fin d', gridLayer K d' i = i.val % K + 1 := fun i => rfl
  have hlayerK : ∀ i : Fin d', gridLayer K d' i ≤ K := fun i => by
    rw [hlayer]; have := Nat.mod_lt i.val (show 0 < K by omega); omega
  -- the normalizing maximum
  have : NeZero N := ⟨by omega⟩
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N => q K (a + (j : ℝ) / N))
    with hMdef
  have hqKM : ∀ j : Fin N, q K (a + (j : ℝ) / N) ≤ M := fun j =>
    Finset.le_sup' (fun j : Fin N => q K (a + (j : ℝ) / N)) (Finset.mem_univ j)
  have hqM : ∀ i : Fin d', q (gridLayer K d' i) (t i) ≤ M := by
    intro i
    refine (layerPrice_mono _ t hc hlam (hlayerK i) _).trans ?_
    have := hqKM ⟨i.val / K, hiK i⟩
    rw [ht_eq]; exact this
  have hq0 : ∀ r y, 0 ≤ q r y := fun r y => layerPrice_nonneg _ t hc hlam r y
  have hlhs0 : 0 ≤ ∑ j, (1 - x j) * c j + lam * (δ * d) := by
    have : 0 ≤ ∑ j, (1 - x j) * c j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hx1 j]) (hc j)
    have : 0 ≤ lam * (δ * d) := by positivity
    linarith
  have hsumM : ∑ i, x i * q (gridLayer K d' i) (t i) ≤ d * M := by
    calc ∑ i, x i * q (gridLayer K d' i) (t i) ≤ ∑ _i : Fin d', M :=
          Finset.sum_le_sum fun i _ => by
            have := hqM i; have := hq0 (gridLayer K d' i) (t i)
            nlinarith [hx0 i, hx1 i]
      _ = d' * M := by simp
      _ ≤ d * M := by
          have hM0 : 0 ≤ M := (hq0 _ _).trans (hqKM ⟨0, hNpos⟩)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast retained_le K d) hM0
  have hMpos : 0 < M := by
    by_contra hM; push Not at hM
    have : ∑ i, x i * q (gridLayer K d' i) (t i) ≤ 0 := by
      have := hsumM; nlinarith
    linarith
  -- `λ δ < M`
  have hlamM : lam / M < 1 / δ := by
    have h1 : lam * (δ * d) < d * M := by
      have : 0 ≤ ∑ j, (1 - x j) * c j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hx1 j]) (hc j)
      linarith
    rw [div_lt_div_iff₀ hMpos hδ]
    nlinarith
  -- telescoping
  have hsite : ∀ i : Fin d', q (gridLayer K d' i - 1) (t i) ≤ c i := fun i =>
    layerPrice_site_le _ t hc hlam i (by rw [hlayer]; omega)
  have hT1 : ∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i) <
      ∑ i, (q (gridLayer K d' i) (t i) - q (gridLayer K d' i - 1) (t i)) := by
    have A : ∑ i, (1 - x i) * q (gridLayer K d' i - 1) (t i) ≤ ∑ i, (1 - x i) * c i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsite i) (by linarith [hx1 i])
    have B : 0 ≤ lam * (δ * d) := by positivity
    have C : ∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i) +
        ∑ i, x i * q (gridLayer K d' i) (t i) =
        ∑ i, (1 - x i) * q (gridLayer K d' i) (t i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have D : ∑ i, (1 - x i) * q (gridLayer K d' i) (t i) -
        ∑ i, (1 - x i) * q (gridLayer K d' i - 1) (t i) ≤
        ∑ i, (q (gridLayer K d' i) (t i) - q (gridLayer K d' i - 1) (t i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hmono := layerPrice_mono (gridLayer K d') t hc hlam
        (Nat.sub_le (gridLayer K d' i) 1) (t i)
      set A := q (gridLayer K d' i) (t i)
      set B := q (gridLayer K d' i - 1) (t i)
      have h2 : 0 ≤ x i * (A - B) := mul_nonneg (hx0 i) (by linarith)
      have e : A - B - ((1 - x i) * A - (1 - x i) * B) = x i * (A - B) := by ring
      linarith
    linarith
  have hT2 : ∑ i, (q (gridLayer K d' i) (t i) - q (gridLayer K d' i - 1) (t i)) =
      ∑ j : Fin N, (q K (a + (j : ℝ) / N) - q 0 (a + (j : ℝ) / N)) := by
    set g : ℕ → ℝ := fun i => q (i % K + 1) (a + ((i / K : ℕ) : ℝ) / N) -
      q (i % K + 1 - 1) (a + ((i / K : ℕ) : ℝ) / N) with hg
    have e1 : ∑ i : Fin d', (q (gridLayer K d' i) (t i) - q (gridLayer K d' i - 1) (t i)) =
        ∑ i : Fin d', g i.val := rfl
    rw [e1, Fin.sum_univ_eq_sum_range g d', hd', sum_range_mul_split,
      Fin.sum_univ_eq_sum_range (fun j => q K (a + (j : ℝ) / N) - q 0 (a + (j : ℝ) / N)) N]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : ∀ r ∈ range K, g (K * j + r) =
        q (r + 1) (a + (j : ℝ) / N) - q r (a + (j : ℝ) / N) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hm : (K * j + r) % K = r := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
      have hd : (K * j + r) / K = j := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      simp only [hg, hm, hd, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl e2, Finset.sum_range_sub (fun r => q r (a + (j : ℝ) / N))]
  have hT3 : ∑ j : Fin N, (q K (a + (j : ℝ) / N) - q 0 (a + (j : ℝ) / N)) ≤ N * M := by
    calc ∑ j : Fin N, (q K (a + (j : ℝ) / N) - q 0 (a + (j : ℝ) / N)) ≤ ∑ _j : Fin N, M :=
          Finset.sum_le_sum fun j _ => by linarith [hqKM j, hq0 0 (a + (j : ℝ) / N)]
      _ = N * M := by simp
  have hTel : ∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i) < N * M := by
    linarith
  -- the layer bound
  set q' : ℕ → ℝ → ℝ := fun r y => q r y / M with hq'
  have hax : PriceAxioms K (lam / M) q' := priceAxioms_layerPrice _ t c hc hlam hMpos K
  have hnorm1 : ∀ j < N, q' K (a + (j : ℝ) / N) ≤ 1 := fun j hj => by
    simp only [hq']; rw [div_le_one hMpos]; exact hqKM ⟨j, hj⟩
  have hnorm2 : ∃ j < N, q' K (a + (j : ℝ) / N) = 1 := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin N => q K (a + (j : ℝ) / N))
    refine ⟨j.val, j.2, ?_⟩
    simp only [hq']
    rw [← hMdef] at hj
    rw [← hj, div_self hMpos.ne']
  obtain ⟨γ, hγ1, hLBr⟩ := hLB N a (lam / M) q' hN ⟨N / 2, by simp [hNdef, gridSize]; omega⟩
    ⟨fl, haNa⟩ (by linarith) (by linarith) (div_nonneg hlam hMpos.le) hlamM hax hnorm1 hnorm2
    n hn
  have hγpos : 0 < γ := lt_of_lt_of_le hγ hγ1
  set G : ℕ → ℝ := fun i => orderEntropy n (kk i) +
    (1 - 2 * (kk i : ℝ) / n) * q' (i % K + 1) (a + ((i / K : ℕ) : ℝ) / N) / γ with hG
  have hlayers : ∀ r ∈ range K, (N : ℝ) * ρ < ∑ j ∈ range N, G (K * j + r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have := hLBr (r + 1) (by omega) (by omega) (fun j => kk (K * j.val + r))
      (fun j => hkk_le _)
    refine lt_of_lt_of_eq this ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => G (K * j + r)) N]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : (K * j.val + r) % K = r := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
    have hd : (K * j.val + r) / K = j.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
    simp only [hG, hm, hd]
  have hsumG : (K : ℝ) * N * ρ < ∑ i : Fin d', G i.val := by
    rw [Fin.sum_univ_eq_sum_range G d', hd', sum_range_mul_split, Finset.sum_comm]
    have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlayers
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hGsplit : ∑ i : Fin d', G i.val = ∑ i : Fin d', orderEntropy n (kk i.val) +
      (∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i)) / (M * γ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hG, hq', hx_eq, hlayer, ht_eq]
    field_simp
  have hqpart : (∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i)) / (M * γ) < N / γmin := by
    calc (∑ i, (1 - 2 * x i) * q (gridLayer K d' i) (t i)) / (M * γ) < N * M / (M * γ) :=
          div_lt_div_of_pos_right hTel (by positivity)
      _ = N / γ := by field_simp
      _ ≤ N / γmin := div_le_div_of_nonneg_left hNr.le hγ hγ1
  -- entropy of the omitted sites
  have hE : ∑ i : Fin d', orderEntropy n (kk i.val) ≤ ∑ i : Fin d, orderEntropy n (k i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => orderEntropy n (kk i)) d']
    have e : ∑ i : Fin d, orderEntropy n (k i) = ∑ i ∈ range d, orderEntropy n (kk i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => orderEntropy n (kk i)) d]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hkk, dif_pos i.2]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (retained_le K d))
      fun i _ _ => orderEntropy_nonneg hn (hkk_le i)
  -- the final inequality
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hDr : (2 * K : ℝ) < D := by exact_mod_cast hKD
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast hd1
  have hρ' : 0 ≤ ρ - 1 / (K * γmin) := by
    by_contra hneg; push Not at hneg
    have h1 : 0 < 1 - 2 * (K : ℝ) / D := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hDr
    have : (1 - 2 * (K : ℝ) / D) * (ρ - 1 / (K * γmin)) < 0 := mul_neg_of_pos_of_neg h1 hneg
    have : 0 ≤ cutoff * Real.log 2 := mul_nonneg hcut (Real.log_nonneg (by norm_num))
    linarith
  have hKN : (d : ℝ) - 2 * K < K * N := by
    have : d < K * N + 2 * K := lt_retained_add K d hK
    have : (d : ℝ) < K * N + 2 * K := by exact_mod_cast this
    linarith
  have hdD : (d : ℝ) * (1 - 2 * K / D) ≤ d - 2 * K :=
    mul_one_sub_le (by linarith) hDd (by positivity)
  have hmain : (K : ℝ) * N * (ρ - 1 / (K * γmin)) < ∑ i : Fin d, orderEntropy n (k i) := by
    rw [mul_sub_inv_eq (K := (K : ℝ)) (N := (N : ℝ)) ρ (by positivity) hγ.ne']
    have h1 := hsumG
    rw [hGsplit] at h1
    linarith only [h1, hqpart, hE]
  have hlow : (d : ℝ) * (cutoff * Real.log 2) ≤ K * N * (ρ - 1 / (K * γmin)) := by
    calc (d : ℝ) * (cutoff * Real.log 2) ≤ d * ((1 - 2 * K / D) * (ρ - 1 / (K * γmin))) :=
          mul_le_mul_of_nonneg_left hfinal hdr.le
      _ = d * (1 - 2 * K / D) * (ρ - 1 / (K * γmin)) := by ring
      _ ≤ (d - 2 * K) * (ρ - 1 / (K * γmin)) := mul_le_mul_of_nonneg_right hdD hρ'
      _ ≤ K * N * (ρ - 1 / (K * γmin)) := mul_le_mul_of_nonneg_right hKN.le hρ'
  have : ∑ i : Fin d, orderEntropy n (k i) ≤ d * (cutoff * Real.log 2) := by
    have := hsum; rw [mul_comm cutoff, mul_assoc] at this
    linarith [show (d : ℝ) * (cutoff * Real.log 2) = cutoff * d * Real.log 2 by ring]
  linarith

end Selector
