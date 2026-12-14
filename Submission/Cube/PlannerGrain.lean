import Submission.Cube.SelectorPolicy
import Submission.Multiscale.PlanCanParams

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The exact-mass planner on the RAM: bounded searches and `Grain`s

`Selector.Planner.j β` is a `Nat.findGreatest` over `j ≤ β` of the test `Fits β (D·2^j)`, whose
left side `3^(D·2^j·θd)` is doubly exponential in `j`; `Selector.Planner.d` is a
`Nat.findGreatest` over the constant range `d ≤ 3D`. Both tests are antitone in the length
(`Selector.Planner.fits_of_le`), so both values are *counts*:

* `j_eq_count`: `j β = #{i < log₂ β : Fits β (D·2^(i+1))}` (given `ln 2 ≤ N'`, `1 ≤ D`; the
  bound `log₂ β` comes from `Selector.Planner.pow_le_of_fits`: `Fits β (D 2^i)` forces
  `2^i ≤ β`), so every tested power is at most `3^(D β θd)`;
* `d_eq_count`: `d β = c - (1 - c % 2)` with `c = #{i < 3D : Fits β ((i+1) n₀)}`.

On a bench with a `Multiscale.PlanCanParams.Budget` `β`, the words `j`, `n₀`, `d`, `L`, the block
alphabets `bits`, `log₂ W` and the feasibility word of `Cube.SelectorPolicy.Feasible` are then
`Grain`s (`jG`, `n0G`, `dG`, `LG`, `bitsG`, `logWG`, `feasG`), built from the combinators of
`Multiscale/PlanCanParams.lean` and `Multiscale/PlanCanList.lean` (credit to their authors). -/

namespace Cube.PlannerGrain
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Multiscale.PlanCanList (count_grain)
open Multiscale.PlanCanParams (grain_sub grain_lift powG bitsAtG sumG Budget countP_lt)
open Selector.Planner (Params N' Fits)

/-! ## Counting an antitone test -/

/-- For a test `p` antitone on `ℕ`, `p i ↔ i < #{i' < n : p i'}` for every `i < n`. -/
theorem countP_anti (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i, p (i + 1) → p i) (n : ℕ) :
    ∀ i < n, p i ↔ i < (List.range n).countP (fun i => decide (p i)) := by
  have hmono : ∀ i j, i ≤ j → p j → p i := by
    intro i j hij
    induction hij with
    | refl => exact id
    | step _ ih => exact fun h => ih (hp _ h)
  by_cases h : ∃ i, ¬ p i
  · have hiff : ∀ i, p i ↔ i < Nat.find h := by
      intro i; constructor
      · intro hi; by_contra hc; push Not at hc; exact Nat.find_spec h (hmono _ _ hc hi)
      · intro hi; by_contra hc; exact Nat.find_min h hi hc
    have e : (fun i => decide (p i)) = fun i => decide (i < Nat.find h) := by
      funext i; exact decide_eq_decide.2 (hiff i)
    rw [e, countP_lt]
    intro i hi
    rw [hiff i]; omega
  · push Not at h
    have : (List.range n).countP (fun i => decide (p i)) = n := by
      rw [List.countP_eq_length.2]
      · simp
      · intro a _; simpa using h a
    rw [this]
    intro i hi
    exact ⟨fun _ => hi, fun _ => h i⟩

/-! ## The planner's searches as counts -/

section Pure
variable (P : Params)

theorem N'_pos (hN : Real.log 2 ≤ N' P) : 0 < N' P :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) hN

/-- `j β` as a count over `i < log₂ β`. -/
theorem j_eq_count (hN : Real.log 2 ≤ N' P) (hD : 1 ≤ P.D) (β : ℕ) :
    Selector.Planner.j P β =
      (List.range (Nat.log 2 β)).countP (fun i => decide (Fits P β (P.D * 2 ^ (i + 1)))) := by
  have hN0 := N'_pos P hN
  set c := (List.range (Nat.log 2 β)).countP (fun i => decide (Fits P β (P.D * 2 ^ (i + 1))))
  have hanti : ∀ i, Fits P β (P.D * 2 ^ (i + 1 + 1)) → Fits P β (P.D * 2 ^ (i + 1)) :=
    fun i h => Selector.Planner.fits_of_le hN0 h
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hc := countP_anti (fun i => Fits P β (P.D * 2 ^ (i + 1))) hanti (Nat.log 2 β)
  have hcle : c ≤ Nat.log 2 β := List.countP_le_length.trans (by simp)
  have hlog : Nat.log 2 β ≤ β := Nat.log_le_self _ _
  unfold Selector.Planner.j
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hcle.trans hlog, fun hc0 => ?_, fun k hck hkβ hk => ?_⟩
  · have := (hc (c - 1) (by omega)).2 (by omega)
    simpa [show c - 1 + 1 = c by omega] using this
  · have h2 := Selector.Planner.pow_le_of_fits hN hD hk
    have hk1 : 1 ≤ k := by omega
    have hkl : k ≤ Nat.log 2 β := Nat.le_log_of_pow_le (by norm_num) h2
    have := (hc (k - 1) (by omega)).1 (by simpa [show k - 1 + 1 = k by omega] using hk)
    omega

/-- `n₀ β ≤ β`. -/
theorem n0_le (hN : Real.log 2 ≤ N' P) (hD : 1 ≤ P.D) (β : ℕ) : Selector.Planner.n0 P β ≤ β := by
  unfold Selector.Planner.n0
  rcases Nat.eq_zero_or_pos (Selector.Planner.j P β) with h0 | h0
  · rw [h0]; simp
  · have hf : Fits P β (P.D * 2 ^ Selector.Planner.j P β) :=
      Nat.findGreatest_of_ne_zero (P := fun j => Fits P β (P.D * 2 ^ j)) (n := β) rfl h0.ne'
    have := Selector.Planner.pow_le_of_fits hN hD hf
    omega

/-- `d β` from the count `c = #{i < 3D : Fits β ((i+1) n₀)}`: the largest odd number `≤ c`. -/
theorem d_eq_count (hN : Real.log 2 ≤ N' P) (β : ℕ) :
    Selector.Planner.d P β =
      (List.range (3 * P.D)).countP
          (fun i => decide (Fits P β ((i + 1) * Selector.Planner.n0 P β))) -
        (1 - (List.range (3 * P.D)).countP
          (fun i => decide (Fits P β ((i + 1) * Selector.Planner.n0 P β))) % 2) := by
  have hN0 := N'_pos P hN
  set n0 := Selector.Planner.n0 P β
  set c := (List.range (3 * P.D)).countP (fun i => decide (Fits P β ((i + 1) * n0)))
  have hanti : ∀ i, Fits P β ((i + 1 + 1) * n0) → Fits P β ((i + 1) * n0) :=
    fun i h => Selector.Planner.fits_of_le hN0 h (Nat.mul_le_mul_right _ (by omega))
  have hc := countP_anti (fun i => Fits P β ((i + 1) * n0)) hanti (3 * P.D)
  have hcle : c ≤ 3 * P.D := List.countP_le_length.trans (by simp)
  unfold Selector.Planner.d
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun he => ⟨?_, ?_⟩, fun k hek hkD hk => ?_⟩
  · rw [Nat.odd_iff]; omega
  · have := (hc (c - (1 - c % 2) - 1) (by omega)).2 (by omega)
    simpa [show c - (1 - c % 2) - 1 + 1 = c - (1 - c % 2) by omega] using this
  · obtain ⟨hko, hkf⟩ := hk
    rw [Nat.odd_iff] at hko
    have := (hc (k - 1) (by omega)).1 (by simpa [show k - 1 + 1 = k by omega] using hkf)
    omega

end Pure

/-! ## Grains -/

noncomputable section Grains
universe U
variable {m : Bool} {ι : Type U} {b : Bench m ι} {S : ι → ℕ} {β : ι → ℕ}
open Bench

/-- The word of the length test `Fits β len`, for lengths `len ≤ K β`. -/
theorem fitsG (P : Params) (hB : Budget b S β) {len : ι → ℕ} (hl : b.Grain S len) (K : ℕ)
    (hK : ∀ i, len i ≤ K * β i) :
    b.Grain S fun i =>
      if 3 ^ (len i * P.θd) < 2 ^ (β i * P.θd + P.θn * len i) + 1 then 1 else 0 := by
  have he : b.Grain S fun i => len i * P.θd := hl.mul (Grain.wc _)
  have heS : Small S fun i => len i * P.θd :=
    (((Small.const S K).mul hB.small).mul (Small.const S P.θd)).mono fun i =>
      Nat.mul_le_mul_right _ (hK i)
  have h3 : Small b.size fun i => 3 ^ (len i * P.θd) :=
    (hB.cpow (3 ^ (K * P.θd)) (2 * (K * P.θd)) (by
      rw [pow_mul 2]; exact Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by norm_num) _)).mono fun i => by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.mul_le_mul_right P.θd (hK i)
        calc len i * P.θd ≤ K * β i * P.θd := this
          _ = K * P.θd * β i := by ring)
  have hl3 := powG 3 (by norm_num) he heS h3
  have hx : b.Grain S fun i => β i * P.θd + P.θn * len i :=
    (hB.grain.mul (Grain.wc _)).add ((Grain.wc _).mul hl)
  have hxle : ∀ i, β i * P.θd + P.θn * len i ≤ (P.θd + P.θn * K) * β i := fun i => by
    have := Nat.mul_le_mul_left P.θn (hK i)
    calc β i * P.θd + P.θn * len i ≤ β i * P.θd + P.θn * (K * β i) := by omega
      _ = (P.θd + P.θn * K) * β i := by ring
  have hxS : Small S fun i => β i * P.θd + P.θn * len i :=
    ((Small.const S _).mul hB.small).mono hxle
  have h2 := Grain.twoPow hx hxS ((hB.powc (P.θd + P.θn * K)).mono fun i =>
    Nat.pow_le_pow_right (by norm_num) (hxle i))
  exact hl3.cmp (h2.add (Grain.wc 1))

theorem fits_word (P : Params) (β len : ℕ) :
    Fits P β len ↔ (if 3 ^ (len * P.θd) < 2 ^ (β * P.θd + P.θn * len) + 1 then 1 else 0) ≠ 0 := by
  unfold Fits; split_ifs <;> omega

variable (Z : SelectorPolicy.Setup)

theorem log2_le_N' : Real.log 2 ≤ N' Z.P := by
  have := Real.log_two_lt_d9; have := Z.hN1; linarith

theorem one_le_D : 1 ≤ Z.P.D := by have := Z.hD3; omega

/-- The block-size exponent `j`. -/
theorem jG (hB : Budget b S β) : b.Grain S fun i => Selector.Planner.j Z.P (β i) := by
  have hn : b.Grain S fun i => Nat.log 2 (β i) := hB.grain.logtwo hB.small
  have hnS : Small S fun i => Nat.log 2 (β i) := hB.small.mono fun i => Nat.log_le_self _ _
  have hBn := hB.lift fun i => Nat.log 2 (β i)
  have jj := chopG hn
  have hj1 := jj.add (Grain.wc 1)
  have hle : ∀ e : During (fun i => Nat.log 2 (β i)), 2 ^ (e.j + 1) ≤ β e.i := fun e =>
    (Nat.pow_le_pow_right (by norm_num) e.hj).trans (Nat.pow_log_le_self 2 (by
      intro h0; have := e.hj; rw [h0] at this; simp at this))
  have hp := Grain.twoPow hj1 ((hBn.small).mono fun e => (Nat.lt_two_pow_self).le.trans (hle e))
    (hBn.pow.mono fun e => Nat.pow_le_pow_right (by norm_num) ((Nat.lt_two_pow_self).le.trans (hle e)))
  have hlen := (Grain.wc Z.P.D).mul hp
  have hf := fitsG Z.P hBn hlen Z.P.D fun e => Nat.mul_le_mul_left _ (hle e)
  exact (count_grain hn hnS (fun i j => decide (Fits Z.P (β i) (Z.P.D * 2 ^ (j + 1)))) _ hf.dry
    fun e => by rw [decide_eq_true_iff]; exact fits_word _ _ _).congr fun i =>
      (j_eq_count Z.P (log2_le_N' Z) (one_le_D Z) (β i)).symm

theorem j_le (β : ℕ) : Selector.Planner.j Z.P β ≤ β := Nat.findGreatest_le _

/-- The block size `n₀ = 2^j - 1`. -/
theorem n0G (hB : Budget b S β) : b.Grain S fun i => Selector.Planner.n0 Z.P (β i) := by
  have hj := jG Z hB
  have hp := Grain.twoPow hj (hB.small.mono fun i => j_le Z _)
    (hB.pow.mono fun i => Nat.pow_le_pow_right (by norm_num) (j_le Z _))
  exact grain_sub hp (Grain.wc 1)

/-- The block count `d`. -/
theorem dG (hB : Budget b S β) : b.Grain S fun i => Selector.Planner.d Z.P (β i) := by
  have hn : b.Grain S fun _ => 3 * Z.P.D := Grain.wc _
  have hnS : Small S fun _ => 3 * Z.P.D := Small.const _ _
  have hBn := hB.lift fun _ => 3 * Z.P.D
  have jj := chopG hn
  have hlen := (jj.add (Grain.wc 1)).mul (grain_lift (n := fun _ => 3 * Z.P.D) (n0G Z hB))
  have hf := fitsG Z.P hBn hlen (3 * Z.P.D) fun e => by
    have h1 := e.hj
    have h2 := n0_le Z.P (log2_le_N' Z) (one_le_D Z) (β e.i)
    exact Nat.mul_le_mul (by omega) h2
  have hc := count_grain hn hnS
    (fun i j => decide (Fits Z.P (β i) ((j + 1) * Selector.Planner.n0 Z.P (β i)))) _ hf.dry
    fun e => by rw [decide_eq_true_iff]; exact fits_word _ _ _
  exact (grain_sub hc (grain_sub (Grain.wc 1) (hc.residue (Grain.wc 2)))).congr fun i =>
    (d_eq_count Z.P (log2_le_N' Z) (β i)).symm

theorem L_le (β : ℕ) : Selector.Planner.L Z.P β ≤ β := SelectorPolicy.L_le_beta Z.P Z.hN1 β

/-- The number of label positions `L = d n₀`. -/
theorem LG (hB : Budget b S β) : b.Grain S fun i => Selector.Planner.L Z.P (β i) :=
  (dG Z hB).mul (n0G Z hB)

theorem L_small (hB : Budget b S β) : Small S fun i => Selector.Planner.L Z.P (β i) :=
  hB.small.mono fun i => L_le Z _

theorem d_small : Small S fun i => Selector.Planner.d Z.P (β i) :=
  (Small.const S (3 * Z.P.D)).mono fun i => SelectorPolicy.planner_d_le Z.P (β i)

/-- `n₀ (i+1) ≤ L ≤ β` for every block `i < d`. -/
theorem prefix_le_beta (β i : ℕ) (hi : i < Selector.Planner.d Z.P β) :
    Selector.Planner.n0 Z.P β * (i + 1) ≤ β :=
  calc Selector.Planner.n0 Z.P β * (i + 1) = (i + 1) * Selector.Planner.n0 Z.P β := mul_comm _ _
    _ ≤ Selector.Planner.d Z.P β * Selector.Planner.n0 Z.P β := Nat.mul_le_mul_right _ hi
    _ = Selector.Planner.L Z.P β := rfl
    _ ≤ β := L_le Z β

/-- The alphabet bits of block `j i < d`. -/
theorem bitsG {j : ι → ℕ} (hB : Budget b S β) (hj : b.Grain S j)
    (hjd : ∀ i, j i < Selector.Planner.d Z.P (β i)) :
    b.Grain S fun i => Selector.Planner.bits Z.P (β i) (j i) :=
  (bitsAtG hB ((n0G Z hB).mul (hj.add (Grain.wc 1))) fun i => prefix_le_beta Z _ _ (hjd i)).congr
    fun _ => rfl

theorem bits_le' (β i : ℕ) : Selector.Planner.bits Z.P β i ≤ 2 * β := SelectorPolicy.bitsAt_le _ _

/-- `log₂ W = ∑_{i < d} n₀ r_i`. -/
theorem logWG (hB : Budget b S β) : b.Grain S fun i => Selector.Planner.logW Z.P (β i) := by
  have hD := dG Z hB
  have hB' := hB.lift fun i => Selector.Planner.d Z.P (β i)
  have jj := chopG hD
  have g := (n0G Z hB').mul (bitsG Z hB' jj fun e => e.hj)
  exact sumG hD (d_small Z) _ g.dry
    (((hB.grain.small.mul (Small.const _ 2)).mul hB.grain.small).mono fun i =>
      (SelectorPolicy.logW_le Z.P (β i)).trans (by
        have := Nat.mul_le_mul_left (2 * β i) (L_le Z (β i))
        calc 2 * β i * Selector.Planner.L Z.P (β i) ≤ 2 * β i * β i := this
          _ = β i * 2 * β i := by ring))

/-- **Feasibility test** of `Cube.SelectorPolicy.Feasible`, with the ceiling logarithm `cl` of
the query count given as a word: `pv ≠ 0` iff `1 ≤ L`, every alphabet is nonempty and
`δd (2L + cl) + 8 δn β L ≤ δd log₂ W`. -/
theorem feasG {cl : ι → ℕ} (hB : Budget b S β) (hc : b.Grain S cl) :
    ∃ pv : ι → ℕ, b.Grain S pv ∧ ∀ i, (1 ≤ Selector.Planner.L Z.P (β i) ∧
      (∀ j < Selector.Planner.d Z.P (β i), 1 ≤ Selector.Planner.bits Z.P (β i) j) ∧
      Z.δd * (2 * Selector.Planner.L Z.P (β i) + cl i) +
          8 * Z.δn * β i * Selector.Planner.L Z.P (β i) ≤
        Z.δd * Selector.Planner.logW Z.P (β i)) ↔ pv i ≠ 0 := by
  have hL := LG Z hB
  have hD := dG Z hB
  have f1 := (Grain.wc 0).cmp hL
  have hB' := hB.lift fun i => Selector.Planner.d Z.P (β i)
  have jj := chopG hD
  have zb := (bitsG Z hB' jj fun e => e.hj).cmp (Grain.wc 1)
  have cnt := count_grain hD (d_small Z)
    (fun i j => decide (Selector.Planner.bits Z.P (β i) j = 0)) _ zb.dry
    (fun e => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  have f2 := cnt.cmp (Grain.wc 1)
  have lhs := ((Grain.wc Z.δd).mul (((Grain.wc 2).mul hL).add hc)).add
    (((Grain.wc (8 * Z.δn)).mul hB.grain).mul hL)
  have rhs := (Grain.wc Z.δd).mul (logWG Z hB)
  have f3 := grain_sub (Grain.wc 1) (rhs.cmp lhs)
  refine ⟨_, (f1.mul f2).mul f3, fun i => ?_⟩
  have e2 : (∀ j < Selector.Planner.d Z.P (β i), 1 ≤ Selector.Planner.bits Z.P (β i) j) ↔
      (List.range (Selector.Planner.d Z.P (β i))).countP
        (fun j => decide (Selector.Planner.bits Z.P (β i) j = 0)) = 0 := by
    rw [List.countP_eq_zero]
    simp only [List.mem_range, decide_eq_true_eq]
    exact ⟨fun h j hj => by have := h j hj; omega, fun h j hj => by have := h j hj; omega⟩
  rw [e2]
  simp only [mul_ne_zero_iff]
  split_ifs <;> omega

end Grains

end Cube.PlannerGrain
