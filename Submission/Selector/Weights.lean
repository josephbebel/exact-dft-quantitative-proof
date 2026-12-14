import Submission.Selector.Planner

set_option autoImplicit false

/-! # Physical weights of the planner

The rank lemma (`Selector.selector_charMask_at_cutoff`) needs the normalized block weights
`w_i = (½ ln q) / z` in increasing order, compared with the reference grid
`t_i = a + ⌊i/K⌋/N` scaled by `ω = M L / z`
(`research/dft_path_review/integer_transfer.md`, "Physical weights and integral rounding").

With `q_i = 2^(bits)` the planner gives exactly `w_i = bits_(d-1-i) / (2β)`, and the alphabet
bounds give `|w_i − (1 − ω + ω i/d)| ≤ 1/(2β)` (`weight_affine`). Grid rounding then costs
`ω (|1/ω − 1 − a*| + 2/N + 3K/d)` (`weight_grid`). -/

namespace Selector.Planner

open Finset Filter

/-- Upper alphabet bound: if `2S ln(17/8) ≤ 2β ln 2`, then
`bitsAt β S · ln 2 ≤ 2β ln 2 − 2S ln(17/8)`. -/
lemma bitsAt_upper (β S : ℕ) (h : (S : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2) :
    (bitsAt β S : ℝ) * Real.log 2 ≤ 2 * β * Real.log 2 - 2 * S * Real.log (17 / 8) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hM : Real.log (17 / 8) = Real.log 17 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), h8]
  -- `17^(2S) ≤ 2^(2β) 8^(2S)` in ℕ
  have hreal : ((17 : ℝ) ^ (2 * S)) ≤ (2 : ℝ) ^ (2 * β) * 8 ^ (2 * S) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, h8]
    push_cast
    rw [hM] at h
    nlinarith
  have hnat : 17 ^ (2 * S) ≤ 2 ^ (2 * β) * 8 ^ (2 * S) := by exact_mod_cast hreal
  set q := 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) with hq
  have hq1 : q ≠ 0 := by
    rw [hq]; exact (Nat.div_pos hnat (by positivity)).ne'
  have h1 : 2 ^ bitsAt β S ≤ q := Nat.pow_log_le_self 2 hq1
  have h2 : q * 17 ^ (2 * S) ≤ 2 ^ (2 * β) * 8 ^ (2 * S) := Nat.div_mul_le_self _ _
  have h3 : 2 ^ bitsAt β S * 17 ^ (2 * S) ≤ 2 ^ (2 * β) * 8 ^ (2 * S) :=
    (Nat.mul_le_mul_right _ h1).trans h2
  have h4 : ((2 : ℝ) ^ bitsAt β S * 17 ^ (2 * S)) ≤ (2 : ℝ) ^ (2 * β) * 8 ^ (2 * S) := by
    exact_mod_cast h3
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, h8] at h5
  rw [hM]
  push_cast at h5
  linarith

variable (P : Params)

/-- Normalized weight of the `i`-th block in increasing order: `bits_(d-1-i) / (2β)`. -/
noncomputable def w (β : ℕ) (i : ℕ) : ℝ := (bits P β (d P β - 1 - i) : ℝ) / (2 * β)

/-- The physical scale `ω = M L / z`. -/
noncomputable def ω (β : ℕ) : ℝ := Real.log (17 / 8) * L P β / (β * Real.log 2)

variable {P}

/-- **Affine profile.** If `L M ≤ z`, every block weight lies within `1/(2β)` of
`1 − ω + ω i/d`, and in `[0, 1]`. -/
theorem weight_affine {β : ℕ} (hβ : 1 ≤ β)
    (hLM : (L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2) {i : ℕ} (hi : i < d P β) :
    |w P β i - (1 - ω P β + ω P β * i / d P β)| ≤ 1 / (2 * β) ∧
      0 ≤ w P β i ∧ w P β i ≤ 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
  have hβr : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  set dd := d P β with hdd
  set n := n0 P β with hn
  have hdpos : (0 : ℝ) < dd := by
    have : 0 < dd := by omega
    exact_mod_cast this
  -- the block index `i' = d - 1 - i`, with `S = n (i' + 1) = n (d - i)`
  set S := n * (dd - 1 - i + 1) with hS
  have hSeq : (S : ℝ) = n * (dd - i) := by
    rw [hS]; push_cast [show dd - 1 - i + 1 = dd - i by omega, Nat.cast_sub hi.le]; ring
  have hL : (L P β : ℝ) = dd * n := by simp [L, hdd, hn]
  have hSL : (S : ℝ) ≤ L P β := by
    rw [hSeq, hL]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (dd : ℝ) - i ≤ dd := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith
    nlinarith
  have hSM : (S : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 :=
    le_trans (mul_le_mul_of_nonneg_right hSL hM.le) hLM
  have hup := bitsAt_upper β S hSM
  have hlo := bitsAt_lower β S
  have hb : bits P β (dd - 1 - i) = bitsAt β S := rfl
  -- `ω i / d` form of `S M / z`
  have hz : (0 : ℝ) < β * Real.log 2 := by positivity
  have hkey : 1 - ω P β + ω P β * i / dd = 1 - S * Real.log (17 / 8) / (β * Real.log 2) := by
    unfold ω
    rw [hSeq, hL]
    field_simp
    ring
  rw [hkey]
  unfold w
  rw [hb]
  have e1 : (bitsAt β S : ℝ) / (2 * β) = (bitsAt β S * Real.log 2) / (2 * (β * Real.log 2)) := by
    field_simp
  have e2 : 1 - S * Real.log (17 / 8) / (β * Real.log 2) =
      (2 * β * Real.log 2 - 2 * S * Real.log (17 / 8)) / (2 * (β * Real.log 2)) := by
    field_simp
  have e3 : 1 / (2 * (β : ℝ)) = Real.log 2 / (2 * (β * Real.log 2)) := by field_simp
  rw [e1, e2, e3]
  have hden : (0 : ℝ) < 2 * (β * Real.log 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden, abs_le]
    constructor <;> nlinarith
  · positivity
  · rw [div_le_one hden]
    have : (0 : ℝ) ≤ S * Real.log (17 / 8) := by positivity
    linarith

/-! ## The reference grid -/

/-- The grid origin `2 ⌊N a*/2⌋ / N` lies in `(a* − 2/N, a*]`. -/
lemma gridStart_close (N : ℕ) (hN : 0 < N) (aStar : ℝ) :
    |(2 * ⌊(N : ℝ) * aStar / 2⌋ : ℝ) / N - aStar| ≤ 2 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Int.floor_le ((N : ℝ) * aStar / 2)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * aStar / 2)
  have hup : (2 * ⌊(N : ℝ) * aStar / 2⌋ : ℝ) / N ≤ aStar := by
    rw [div_le_iff₀ hNr]; linarith
  have hlo : aStar - 2 / N ≤ (2 * ⌊(N : ℝ) * aStar / 2⌋ : ℝ) / N := by
    rw [le_div_iff₀ hNr]
    have : (aStar - 2 / (N : ℝ)) * N = N * aStar - 2 := by field_simp
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Index rounding: for `i = jK + r` with `r < K`, `K N ≤ d < K N + 2K`,
`|i/d − j/N| ≤ 3K/d`. -/
lemma index_close (K N dd i : ℕ) (hK : 0 < K) (hN : 0 < N) (hKN : K * N ≤ dd)
    (hdK : dd < K * N + 2 * K) (hi : i < K * N) :
    |(i : ℝ) / dd - ((i / K : ℕ) : ℝ) / N| ≤ 3 * K / dd := by
  set j := i / K with hj
  set r := i % K with hr
  have hijr : i = j * K + r := by rw [hj, hr, Nat.div_add_mod' i K]
  have hrK : r < K := Nat.mod_lt _ hK
  have hjN : j < N := by
    rw [hj]; exact Nat.div_lt_of_lt_mul hi
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : (0 : ℝ) < dd := by
    have : 0 < dd := lt_of_lt_of_le (Nat.mul_pos hK hN) hKN
    exact_mod_cast this
  have hKNd : (K : ℝ) * N ≤ dd := by exact_mod_cast hKN
  have hdK' : (dd : ℝ) < K * N + 2 * K := by exact_mod_cast hdK
  have hir : (i : ℝ) = j * K + r := by exact_mod_cast hijr
  have hrK' : (r : ℝ) < K := by exact_mod_cast hrK
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- `i/d − j/N = (i N − j d)/(d N)` and `|i N − j d| ≤ 3 K N`
  have e : (i : ℝ) / dd - (j : ℝ) / N = ((i : ℝ) * N - j * dd) / (dd * N) := by
    field_simp
  have hdN : (0 : ℝ) < dd * N := mul_pos hd hNr
  rw [e, abs_div, abs_of_pos hdN, div_le_div_iff₀ hdN hd]
  have hX : |(i : ℝ) * N - j * dd| ≤ 3 * K * N := by
    rw [abs_le]
    constructor
    · have : (i : ℝ) * N - j * dd ≥ -(2 * K * j) := by rw [hir]; nlinarith
      nlinarith
    · have : (i : ℝ) * N - j * dd ≤ r * N := by rw [hir]; nlinarith
      nlinarith
  calc |(i : ℝ) * N - j * dd| * dd ≤ 3 * K * N * dd := mul_le_mul_of_nonneg_right hX hd.le
    _ = 3 * K * (dd * N) := by ring

variable (P)

/-- **Grid comparison.** With `ω > 0`, any origin `a` within `2/N` of `a*` and the grid
`t_i = a + ⌊i/K⌋/N` on `K N` sites (`K N ≤ d < K N + 2K`):
`|w_i − ω t_i| ≤ 1/(2β) + ω (|1/ω − 1 − a*| + 2/N + 3K/d)`. -/
theorem weight_grid {β : ℕ} (hβ : 1 ≤ β)
    (hLM : (L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2) (hω : 0 < ω P β)
    (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (hKN : K * N ≤ d P β) (hdK : d P β < K * N + 2 * K)
    (aStar a : ℝ) (ha : |a - aStar| ≤ 2 / N) {i : ℕ} (hi : i < K * N) :
    |w P β i - ω P β * (a + ((i / K : ℕ) : ℝ) / N)| ≤
      1 / (2 * β) + ω P β * (|1 / ω P β - 1 - aStar| + 2 / N + 3 * K / d P β) := by
  have hid : i < d P β := lt_of_lt_of_le hi hKN
  obtain ⟨h1, -, -⟩ := weight_affine hβ hLM hid
  have h2 := index_close K N (d P β) i hK hN hKN hdK hi
  set om := ω P β
  have hsplit : w P β i - om * (a + ((i / K : ℕ) : ℝ) / N) =
      (w P β i - (1 - om + om * i / d P β)) + om * (1 / om - 1 - aStar) +
        om * (aStar - a) + om * ((i : ℝ) / d P β - ((i / K : ℕ) : ℝ) / N) := by
    field_simp; ring
  rw [hsplit]
  have habs : ∀ x y z u : ℝ, |x + y + z + u| ≤ |x| + |y| + |z| + |u| := by
    intro x y z u
    have := abs_add_le (x + y + z) u
    have := abs_add_le (x + y) z
    have := abs_add_le x y
    linarith
  refine (habs _ _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hω, abs_sub_comm aStar a]
  have : om * |1 / om - 1 - aStar| + om * |a - aStar| +
      om * |(i : ℝ) / d P β - ((i / K : ℕ) : ℝ) / N| ≤
      om * (|1 / om - 1 - aStar| + 2 / N + 3 * K / d P β) := by
    rw [mul_add, mul_add]
    have := mul_le_mul_of_nonneg_left ha hω.le
    have := mul_le_mul_of_nonneg_left h2 hω.le
    linarith
  linarith

/-! ## The planner instance -/

variable {P}

/-- `2 ⌊d/(2K)⌋` grid sizes: `K N ≤ d < K N + 2K`. -/
lemma grid_bounds (K dd : ℕ) (hK : 0 < K) :
    K * (2 * (dd / (2 * K))) ≤ dd ∧ dd < K * (2 * (dd / (2 * K))) + 2 * K := by
  have h1 := Nat.div_add_mod dd (2 * K)
  have h2 := Nat.mod_lt dd (show 0 < 2 * K by omega)
  have e : K * (2 * (dd / (2 * K))) = 2 * K * (dd / (2 * K)) := by ring
  rw [e]
  constructor <;> omega

/-- **Physical weights, eventually.** Take the grid origin `a* = N'/M − 1`, block-count floor
`D`, `K ≥ 1` with `2K ≤ D`, and any `η` above the margin
`1/(M(1/N' − 2/D)) − N'/M + 2/N_D + 3K/D` (`N_D = 2⌊D/(2K)⌋`). Then for all large budgets,
every retained site `i < K N` has `|w_i − ω t_i| ≤ η` with
`t_i = 2⌊N a*/2⌋/N + ⌊i/K⌋/N`, `N = 2⌊d/(2K)⌋`, and `0 < ω ≤ 1`. -/
theorem weights_eventually (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hA : 2 / (P.D : ℝ) < 1 / N' P)
    (hMN : Real.log (17 / 8) ≤ N' P) (K : ℕ) (hK : 0 < K) (hKD : 2 * K ≤ P.D) {η : ℝ}
    (hη : 1 / (Real.log (17 / 8) * (1 / N' P - 2 / P.D)) - N' P / Real.log (17 / 8) +
        2 / (2 * (P.D / (2 * K)) : ℕ) + 3 * K / P.D < η) :
    ∀ᶠ β : ℕ in atTop, 0 < ω P β ∧ ω P β ≤ 1 ∧
      ∀ i < K * (2 * (d P β / (2 * K))),
        |w P β i - ω P β * ((2 * ⌊((2 * (d P β / (2 * K)) : ℕ) : ℝ) *
            (N' P / Real.log (17 / 8) - 1) / 2⌋ : ℝ) / (2 * (d P β / (2 * K)) : ℕ) +
          ((i / K : ℕ) : ℝ) / (2 * (d P β / (2 * K)) : ℕ))| ≤ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
  have hN : 0 < N' P := by linarith
  have hDr : (3 : ℝ) ≤ P.D := by exact_mod_cast hD3
  set NDn : ℕ := 2 * (P.D / (2 * K)) with hNDn
  have hND : 0 < NDn := by
    have : 1 ≤ P.D / (2 * K) := (Nat.one_le_div_iff (by omega)).mpr hKD
    omega
  -- the margin left for `1/(2β)`
  set marg : ℝ := 1 / (Real.log (17 / 8) * (1 / N' P - 2 / P.D)) - N' P / Real.log (17 / 8) +
    2 / (NDn : ℝ) + 3 * K / P.D with hmarg
  have hgap : 0 < η - marg := by rw [hmarg]; linarith
  obtain ⟨B0, hB0⟩ := exists_nat_ge (1 / (2 * (η - marg)))
  filter_upwards [structure_eventually hN1 hD3, eventually_ge_atTop (max B0 1)] with β hs hβB
  obtain ⟨_, hdD, _, hLN, hLlow⟩ := hs
  have hβ1 : 1 ≤ β := le_of_max_le_right hβB
  have hβr : (1 : ℝ) ≤ β := by exact_mod_cast hβ1
  have hz : 0 < (β : ℝ) * Real.log 2 := by positivity
  set dd := d P β with hdd
  have hddr : (P.D : ℝ) ≤ dd := by exact_mod_cast hdD
  -- `ω` bounds
  have hLM : (L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 := by
    have h0 : (0 : ℝ) ≤ L P β := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hMN h0
    linarith
  have hωup : ω P β ≤ Real.log (17 / 8) / N' P := by
    unfold ω
    rw [div_le_div_iff₀ hz hN]
    nlinarith
  have hAp : 0 < 1 / N' P - 2 / P.D := by linarith
  have hωlo : Real.log (17 / 8) * (1 / N' P - 2 / P.D) ≤ ω P β := by
    unfold ω
    rw [le_div_iff₀ hz]
    nlinarith
  have hωpos : 0 < ω P β := lt_of_lt_of_le (by positivity) hωlo
  have hω1 : ω P β ≤ 1 := hωup.trans ((div_le_one hN).mpr hMN)
  refine ⟨hωpos, hω1, fun i hi => ?_⟩
  -- grid facts
  set Nn : ℕ := 2 * (dd / (2 * K)) with hNn
  obtain ⟨hKN, hdK⟩ := grid_bounds K dd hK
  have hNmono : NDn ≤ Nn := by
    rw [hNDn, hNn]; exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hdD)
  have hNpos : 0 < Nn := lt_of_lt_of_le hND hNmono
  have hgrid := weight_grid P hβ1 hLM hωpos K Nn hK hNpos hKN hdK (N' P / Real.log (17 / 8) - 1)
    _ (gridStart_close Nn hNpos _) hi
  refine hgrid.trans ?_
  -- bound each term
  have h1 : |1 / ω P β - 1 - (N' P / Real.log (17 / 8) - 1)| ≤
      1 / (Real.log (17 / 8) * (1 / N' P - 2 / P.D)) - N' P / Real.log (17 / 8) := by
    have hinvlo : N' P / Real.log (17 / 8) ≤ 1 / ω P β := by
      rw [le_div_iff₀ hωpos]
      calc N' P / Real.log (17 / 8) * ω P β ≤ N' P / Real.log (17 / 8) *
            (Real.log (17 / 8) / N' P) := mul_le_mul_of_nonneg_left hωup (by positivity)
        _ = 1 := by field_simp
    have hinvup : 1 / ω P β ≤ 1 / (Real.log (17 / 8) * (1 / N' P - 2 / P.D)) :=
      one_div_le_one_div_of_le (by positivity) hωlo
    rw [abs_le]; constructor <;> linarith
  have h2 : 2 / (Nn : ℝ) ≤ 2 / (NDn : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hND)
    exact_mod_cast hNmono
  have h3 : 3 * (K : ℝ) / dd ≤ 3 * K / P.D :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hddr
  have h4 : 1 / (2 * (β : ℝ)) ≤ η - marg := by
    have hB : (B0 : ℝ) ≤ β := by exact_mod_cast le_of_max_le_left hβB
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (η - marg))).mp (hB0.trans hB)
    nlinarith
  have hsum : |1 / ω P β - 1 - (N' P / Real.log (17 / 8) - 1)| + 2 / (Nn : ℝ) + 3 * K / dd ≤
      marg := by rw [hmarg]; linarith
  have hsum0 : 0 ≤ |1 / ω P β - 1 - (N' P / Real.log (17 / 8) - 1)| + 2 / (Nn : ℝ) +
      3 * K / dd := by positivity
  have : ω P β * (|1 / ω P β - 1 - (N' P / Real.log (17 / 8) - 1)| + 2 / (Nn : ℝ) +
      3 * K / dd) ≤ marg := by nlinarith
  linarith

/-! ## The band inequality -/

/-- The block length grows without bound. -/
lemma n0_tendsto (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hA : 2 / (P.D : ℝ) < 1 / N' P) (c : ℝ) :
    ∀ᶠ β : ℕ in atTop, c ≤ n0 P β := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAp : 0 < 1 / N' P - 2 / P.D := by linarith
  have hD0 : (0 : ℝ) < 3 * P.D := by
    have : (3 : ℝ) ≤ P.D := by exact_mod_cast hD3
    linarith
  obtain ⟨B0, hB0⟩ := exists_nat_ge (|c| * (3 * P.D) / ((1 / N' P - 2 / P.D) * Real.log 2))
  filter_upwards [structure_eventually hN1 hD3, eventually_ge_atTop B0] with β hs hβ
  obtain ⟨_, _, hd3, _, hLlow⟩ := hs
  have hB : (B0 : ℝ) ≤ β := by exact_mod_cast hβ
  have hd3r : (d P β : ℝ) ≤ 3 * P.D := by exact_mod_cast hd3
  have hL : (L P β : ℝ) = d P β * n0 P β := by simp [L]
  have hn0 : (0 : ℝ) ≤ n0 P β := Nat.cast_nonneg _
  -- `|c| · 3D ≤ (1/N' − 2/D) z ≤ L ≤ 3D n₀`
  have h1 : |c| * (3 * P.D) ≤ (1 / N' P - 2 / P.D) * (β * Real.log 2) := by
    have := (div_le_iff₀ (by positivity)).mp (hB0.trans hB)
    nlinarith
  have h2 : (L P β : ℝ) ≤ 3 * P.D * n0 P β := by
    rw [hL]; exact mul_le_mul_of_nonneg_right hd3r hn0
  have : |c| * (3 * P.D) ≤ n0 P β * (3 * P.D) := by linarith
  have := le_of_mul_le_mul_right this hD0
  linarith [le_abs_self c]

/-- **Band inequality, eventually.** For `δ > 0` and `8K < 11 δ D`, eventually the band
hypothesis of the rank lemma holds with `β_band = 2 δ L`:
`(n ω δd + (δ/4) d' n + d' (4d'+1)^(8N) + n (d − d'))/2 + (∑ |w_i|)/2 ≤ 2 δ L`, where `n = n₀`,
`N = 2⌊d/(2K)⌋` and `d' = K N`. -/
theorem band_eventually (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hA : 2 / (P.D : ℝ) < 1 / N' P)
    (hMN : Real.log (17 / 8) ≤ N' P) (K : ℕ) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    (hKδ : 8 * (K : ℝ) < 11 * δ * P.D) :
    ∀ᶠ β : ℕ in atTop,
      ((n0 P β : ℝ) * ω P β * (δ * d P β) +
          δ / 4 * ((K * (2 * (d P β / (2 * K))) : ℕ) : ℝ) * n0 P β +
          ((K * (2 * (d P β / (2 * K))) : ℕ) : ℝ) *
            (4 * ((K * (2 * (d P β / (2 * K))) : ℕ) : ℝ) + 1) ^ (8 * (2 * (d P β / (2 * K)))) +
          (n0 P β : ℝ) * (d P β - ((K * (2 * (d P β / (2 * K))) : ℕ) : ℝ))) / 2 +
        (∑ i ∈ range (d P β), |w P β i|) / 2 ≤ 2 * δ * L P β := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
  have hN : 0 < N' P := by linarith
  have hDr : (3 : ℝ) ≤ P.D := by exact_mod_cast hD3
  -- the bounded part: `d' (4d'+1)^(8N) + d ≤ Cst`
  set Cst : ℝ := 3 * P.D * (12 * P.D + 1) ^ (24 * P.D) + 3 * P.D with hCst
  set g : ℝ := 11 * δ * P.D / 8 - K with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  filter_upwards [structure_eventually hN1 hD3, n0_tendsto hN1 hD3 hA (Cst / (2 * g)),
    eventually_ge_atTop 1] with β hs hn hβ1
  obtain ⟨_, hdD, hd3, hLN, _⟩ := hs
  set dd := d P β
  set n := n0 P β
  set Nn := 2 * (dd / (2 * K))
  set dp := K * Nn
  have hβr : (1 : ℝ) ≤ β := by exact_mod_cast hβ1
  have hz : 0 < (β : ℝ) * Real.log 2 := by positivity
  obtain ⟨hKN, hdK⟩ := grid_bounds K dd hK
  have hNn : Nn ≤ 3 * P.D := by
    have : Nn ≤ dd := by
      calc Nn ≤ K * Nn := Nat.le_mul_of_pos_left _ hK
        _ ≤ dd := hKN
    omega
  have hdp : dp ≤ 3 * P.D := hKN.trans hd3
  -- real casts
  have hddr : (P.D : ℝ) ≤ dd := by exact_mod_cast hdD
  have hdd3 : (dd : ℝ) ≤ 3 * P.D := by exact_mod_cast hd3
  have hdpr : (dp : ℝ) ≤ dd := by exact_mod_cast hKN
  have hdK' : (dd : ℝ) - dp ≤ 2 * K := by
    have : (dd : ℝ) < dp + 2 * K := by exact_mod_cast hdK
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hL : (L P β : ℝ) = dd * n := by simp [L, dd, n]
  -- `ω ≤ 1`
  have hω1 : ω P β ≤ 1 := by
    have hLM : (L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 := by
      have h0 : (0 : ℝ) ≤ L P β := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hMN h0
      linarith
    unfold ω; rw [div_le_one hz]; linarith
  have hω0 : 0 ≤ ω P β := by unfold ω; positivity
  -- the constant term
  have hpow : ((dp : ℕ) : ℝ) * (4 * (dp : ℝ) + 1) ^ (8 * Nn) ≤
      3 * P.D * (12 * P.D + 1) ^ (24 * P.D) := by
    have hdpr3 : (dp : ℝ) ≤ 3 * P.D := by exact_mod_cast hdp
    have hbase : (1 : ℝ) ≤ 12 * P.D + 1 := by linarith
    have h1 : (4 * (dp : ℝ) + 1) ^ (8 * Nn) ≤ (12 * P.D + 1) ^ (8 * Nn) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (12 * (P.D : ℝ) + 1) ^ (8 * Nn) ≤ (12 * P.D + 1) ^ (24 * P.D) :=
      pow_le_pow_right₀ hbase (by omega)
    have h3 : (0 : ℝ) ≤ (4 * (dp : ℝ) + 1) ^ (8 * Nn) := by positivity
    calc (dp : ℝ) * (4 * (dp : ℝ) + 1) ^ (8 * Nn) ≤ 3 * P.D * (4 * (dp : ℝ) + 1) ^ (8 * Nn) :=
          mul_le_mul_of_nonneg_right hdpr3 h3
      _ ≤ 3 * P.D * (12 * P.D + 1) ^ (24 * P.D) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  -- `∑ |w| ≤ d`
  have hsumw : ∑ i ∈ range dd, |w P β i| ≤ dd := by
    have : ∀ i ∈ range dd, |w P β i| ≤ 1 := by
      intro i hi
      have hLM : (L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 := by
        have h0 : (0 : ℝ) ≤ L P β := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left hMN h0
        linarith
      obtain ⟨-, h0, h1⟩ := weight_affine hβ1 hLM (Finset.mem_range.mp hi)
      rw [abs_of_nonneg h0]; exact h1
    calc ∑ i ∈ range dd, |w P β i| ≤ ∑ _i ∈ range dd, (1 : ℝ) := Finset.sum_le_sum this
      _ = dd := by simp
  -- linear part: `n ω δ d + (δ/4) d' n + n (d − d') ≤ (5δ/4) d n + 2K n`
  have hlin : (n : ℝ) * ω P β * (δ * dd) + δ / 4 * dp * n + n * (dd - dp) ≤
      5 * δ / 4 * dd * n + 2 * K * n := by
    have a1 : (n : ℝ) * ω P β * (δ * dd) ≤ n * 1 * (δ * dd) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω1 hn0) (by positivity)
    have a2 : δ / 4 * (dp : ℝ) * n ≤ δ / 4 * dd * n := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdpr (by positivity)) hn0
    have a3 : (n : ℝ) * (dd - dp) ≤ n * (2 * K) := mul_le_mul_of_nonneg_left hdK' hn0
    nlinarith
  -- `n g ≥ Cst / 2`
  have hng : Cst / 2 ≤ n * g := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * g)).mp hn
    have e : (n : ℝ) * (2 * g) = 2 * (n * g) := by ring
    rw [e] at h
    linarith
  -- `11 δ d/8 − K ≥ g`
  have hgd : g ≤ 11 * δ * dd / 8 - K := by
    have := mul_le_mul_of_nonneg_left hddr hδ.le
    rw [hg]; linarith
  have hfinal : 5 * δ / 4 * dd * n + 2 * K * n + Cst ≤ 4 * δ * (dd * n) := by
    have h1 : (n : ℝ) * g ≤ n * (11 * δ * dd / 8 - K) := mul_le_mul_of_nonneg_left hgd hn0
    have e1 : (n : ℝ) * (11 * δ * dd / 8 - K) = 11 / 8 * (δ * (dd * n)) - K * n := by ring
    have e2 : 5 * δ / 4 * dd * n = 5 / 4 * (δ * (dd * n)) := by ring
    have e3 : 4 * δ * (dd * n) = 4 * (δ * (dd * n)) := by ring
    have e4 : 2 * (K : ℝ) * n = 2 * (K * n) := by ring
    rw [e1] at h1
    rw [e2, e3, e4]
    linarith
  have hC : ((dp : ℕ) : ℝ) * (4 * (dp : ℝ) + 1) ^ (8 * Nn) + dd ≤ Cst := by
    rw [hCst]; linarith
  rw [hL]
  set T : ℝ := ((dp : ℕ) : ℝ) * (4 * (dp : ℝ) + 1) ^ (8 * Nn)
  set S : ℝ := ∑ i ∈ range dd, |w P β i|
  set A : ℝ := (n : ℝ) * ω P β * (δ * dd) + δ / 4 * dp * n + n * (dd - dp)
  have goal : (A + T) / 2 + S / 2 ≤ 2 * δ * (dd * n) := by linarith
  have e : ((n : ℝ) * ω P β * (δ * dd) + δ / 4 * dp * n + T + n * (dd - dp)) / 2 + S / 2 =
      (A + T) / 2 + S / 2 := by simp only [A]; ring
  rw [e]
  exact goal

end Selector.Planner
