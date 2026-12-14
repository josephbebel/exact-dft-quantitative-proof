import Submission.Multiscale.PlanCanParams
import Submission.Selector.SurvivorTest

set_option autoImplicit false

/-! # The survivor test as a machine word

The free plan runs only on odd difference sets whose block type `h` is not heavy
(`Selector.SurvivorTest.Heavy θn θd n h`: `3^(d n θd) ≤ (Π_i mass n h_i)^θd · 2^(θn d n)`, the
rank lemma's cutoff condition by `heavy_iff`). On the machine the test is the word

  `heavyW = [3^(d n θd) < (Π_{i<d} 2^(h_i) C(n,h_i))^θd · 2^(θn d n) + 1]`,

built like the planner's length test `Cube.PlannerGrain.fitsG`: binomials by
`PlanCanParams.chooseG`, the product and the constant power `θd` by a product loop (`prodG`),
the powers of `2` and `3` by `twoPow`/`powG`, one comparison.

* `heavyW_iff`: `heavyW ≠ 0 ↔ Heavy` (for `h` given on `ℕ`);
* `heavyG`: the word is a `Grain`, given `Small` bounds on `n`, `d`, the block counts, and
  `3^(d n θd)`, `2^(θn d n)` in the bench size;
* `not_heavy_zero`: at length shift `0` (`θn = 0`) no type is heavy, so the filter keeps
  every odd set. -/

namespace Cube.SurvivorWord
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanParams (grain_sub grain_lift chooseG powG)

noncomputable section

/-! ## The word and its specification -/

/-- The integer heavy test on a block type given on `ℕ`, as a word. -/
def heavyW (θn θd n d : ℕ) (h : ℕ → ℕ) : ℕ :=
  if 3 ^ (d * n * θd) < (∏ i ∈ range d, Selector.mass n (h i)) ^ θd * 2 ^ (θn * (d * n)) + 1
  then 1 else 0

theorem heavyW_le (θn θd n d : ℕ) (h : ℕ → ℕ) : heavyW θn θd n d h ≤ 1 := by
  unfold heavyW; split_ifs <;> omega

/-- **The word decides `Heavy`.** -/
theorem heavyW_iff (θn θd n d : ℕ) (h : ℕ → ℕ) :
    heavyW θn θd n d h ≠ 0 ↔ Selector.SurvivorTest.Heavy θn θd n (fun i : Fin d => h i) := by
  unfold heavyW Selector.SurvivorTest.Heavy
  rw [← Fin.prod_univ_eq_prod_range (fun i => Selector.mass n (h i)) d]
  split_ifs with hc <;> simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
    true_iff, false_iff] <;> omega

/-- A mass is below `3^n` (the masses sum to `3^n`). -/
theorem mass_le (n h : ℕ) : Selector.mass n h ≤ 3 ^ n := by
  by_cases hh : h ≤ n
  · have hsum : ∑ j ∈ range (n + 1), Selector.mass n j = 3 ^ n := by
      have h := add_pow (2 : ℕ) 1 n
      rw [show (2 : ℕ) + 1 = 3 by norm_num] at h
      rw [h]
      refine sum_congr rfl fun j _ => ?_
      unfold Selector.mass; simp
    rw [← hsum]
    exact single_le_sum (f := fun j => Selector.mass n j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  · unfold Selector.mass
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    exact Nat.zero_le _

/-- For `n ≥ 1` every mass is strictly below `3^n`. -/
theorem mass_lt (n h : ℕ) (hn : 1 ≤ n) : Selector.mass n h < 3 ^ n := by
  by_cases hh : h ≤ n
  · have hsum : ∑ j ∈ range (n + 1), Selector.mass n j = 3 ^ n := by
      have h := add_pow (2 : ℕ) 1 n
      rw [show (2 : ℕ) + 1 = 3 by norm_num] at h
      rw [h]
      refine sum_congr rfl fun j _ => ?_
      unfold Selector.mass; simp
    rw [← hsum]
    -- a second positive term: `j = 0` if `h ≠ 0`, `j = 1` if `h = 0`
    obtain ⟨j, hj, hjh⟩ : ∃ j, j ≤ n ∧ j ≠ h := ⟨if h = 0 then 1 else 0, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
    have hpos : 0 < Selector.mass n j :=
      Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos hj)
    rw [← sum_erase_add _ _ (mem_range.2 (show h < n + 1 by omega))]
    have : Selector.mass n j ≤ ∑ x ∈ (range (n + 1)).erase h, Selector.mass n x :=
      single_le_sum (f := fun x => Selector.mass n x) (fun _ _ => Nat.zero_le _)
        (mem_erase.2 ⟨hjh, mem_range.2 (by omega)⟩)
    omega
  · unfold Selector.mass
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    exact pow_pos (by norm_num) _

theorem prod_mass_le (n d : ℕ) (h : ℕ → ℕ) :
    ∏ i ∈ range d, Selector.mass n (h i) ≤ 3 ^ (d * n) := by
  calc ∏ i ∈ range d, Selector.mass n (h i) ≤ ∏ _i ∈ range d, 3 ^ n :=
        prod_le_prod' fun i _ => mass_le n (h i)
    _ = 3 ^ (d * n) := by rw [prod_const, card_range, ← pow_mul, mul_comm]

/-- **At `θn = 0` no type is heavy** (`n, d, θd ≥ 1`): the survivor filter keeps every set. -/
theorem not_heavy_zero (θd n d : ℕ) (hθd : 1 ≤ θd) (hn : 1 ≤ n) (hd : 1 ≤ d) (h : Fin d → ℕ) :
    ¬ Selector.SurvivorTest.Heavy 0 θd n h := by
  unfold Selector.SurvivorTest.Heavy
  rw [zero_mul, pow_zero, mul_one, not_le]
  have hlt : ∏ i, Selector.mass n (h i) < 3 ^ (d * n) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Fin.prod_univ_succ, show (d' + 1) * n = n + d' * n by ring, pow_add]
    refine Nat.mul_lt_mul_of_lt_of_le (mass_lt n _ hn) ?_ (pow_pos (by norm_num) _)
    calc ∏ i : Fin d', Selector.mass n (h i.succ) ≤ ∏ _i : Fin d', 3 ^ n :=
          prod_le_prod' fun i _ => mass_le n _
      _ = 3 ^ (d' * n) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  calc (∏ i, Selector.mass n (h i)) ^ θd < (3 ^ (d * n)) ^ θd :=
        Nat.pow_lt_pow_left hlt (by omega)
    _ = 3 ^ (d * n * θd) := by rw [← pow_mul]

/-! ## Grains -/

section Grains
universe U
variable {m : Bool} {ι : Type U} {b : Bench m ι} {S : ι → ℕ}

/-- Products over `j < n i` of a family derivable on the scan bench, with factors `≥ 1`. -/
theorem prodG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) (g : ι → ℕ → ℕ)
    (hg : (b.scan n).Dry (fun d => S d.i) w fun d => g d.i d.j)
    (hpos : ∀ i j, j < n i → 1 ≤ g i j)
    (hs : Small b.size fun i => ∏ j ∈ range (n i), g i j) :
    b.Grain S fun i => ∏ j ∈ range (n i), g i j := by
  let F : ι → ℕ → T w := fun i j => ∏ l ∈ range j, g i l
  let c := b.climbs n w F
  have isc : c.Instant (b.scan n) fun e => e :=
    Multiscale.PlanCanList.climbs_scan b n hn.small w F
  have hsub : ∀ i j j', j ≤ j' → j' ≤ n i → ∏ l ∈ range j, g i l ≤ ∏ l ∈ range j', g i l :=
    fun i j j' h h' => prod_le_prod_of_subset_of_one_le' (range_subset_range.2 h) fun l hl _ =>
      hpos i l (by have := mem_range.1 hl; omega)
  have tok : c.Grain (fun e => S e.i) fun e => F e.i e.j :=
    ⟨Dry.token b n S F, (hs.reindex During.i).mono fun e => hsub e.i _ _ e.hj.le le_rfl⟩
  have gc : c.Grain (fun e => S e.i) fun e => g e.i e.j :=
    ⟨Dry.transfer hg isc, (hs.reindex During.i).mono fun e => by
      have hp : 0 < ∏ l ∈ range e.j, g e.i l :=
        prod_pos fun l hl => hpos e.i l (by have := mem_range.1 hl; have := e.hj; omega)
      calc g e.i e.j ≤ (∏ l ∈ range e.j, g e.i l) * g e.i e.j := Nat.le_mul_of_pos_left _ hp
        _ = ∏ l ∈ range (e.j + 1), g e.i l := (prod_range_succ _ _).symm
        _ ≤ ∏ l ∈ range (n e.i), g e.i l := hsub _ _ _ e.hj le_rfl⟩
  have step := tok.mul gc
  exact ⟨cycleG hn hnS F ((Dry.wc 1).congr fun _ => by simp [F])
    (step.dry.congr fun e => by simp [F, prod_range_succ]), hs⟩

/-- **The heavy word is a `Grain`.** The block counts `h i j ≤ n i` are derivable on the scan
over `j < d i`. -/
theorem heavyG (θn θd : ℕ) (hθd : 1 ≤ θd) {n d : ι → ℕ} {h : ι → ℕ → ℕ} (hn : b.Grain S n)
    (hnS : Small S n) (hd : b.Grain S d) (hdS : Small S d)
    (hh : (b.scan d).Grain (fun e => S e.i) fun e => h e.i e.j)
    (hhS : Small (fun e : During d => S e.i) fun e => h e.i e.j)
    (hhn : ∀ i j, j < d i → h i j ≤ n i)
    (h2n : Small b.size fun i => 2 ^ n i)
    (h3 : Small b.size fun i => 3 ^ (d i * n i * θd))
    (h2 : Small b.size fun i => 2 ^ (θn * (d i * n i))) :
    b.Grain S fun i => heavyW θn θd (n i) (d i) (h i) := by
  have hn' : (b.scan d).Grain (fun e => S e.i) fun e => n e.i := grain_lift hn
  have h2n' : Small (b.scan d).size fun e => 2 ^ n e.i := h2n.reindex _
  have hpw := Grain.twoPow hh hhS (h2n'.mono fun e =>
    Nat.pow_le_pow_right (by norm_num) (hhn e.i e.j e.hj))
  have hch := chooseG hn' hh hhS h2n'
  have hmass : (b.scan d).Grain (fun e => S e.i) fun e => Selector.mass (n e.i) (h e.i e.j) :=
    (hpw.mul hch).congr fun e => rfl
  have hle3 : ∀ i, (∏ j ∈ range (d i), Selector.mass (n i) (h i j)) ≤ 3 ^ (d i * n i * θd) :=
    fun i => (prod_mass_le _ _ _).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_mul_of_pos_right _ (by omega)))
  have hP := prodG hd hdS (fun i j => Selector.mass (n i) (h i j)) hmass.dry
    (fun i j hj => Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos (hhn i j hj)))
    (h3.mono hle3)
  -- the constant power `θd`, as a product loop
  have hPθ := prodG (Grain.wc θd) (Small.const _ θd)
    (fun i _ => ∏ j ∈ range (d i), Selector.mass (n i) (h i j)) (grain_lift hP).dry
    (fun i j _ => prod_pos fun l hl => Nat.mul_pos (pow_pos two_pos _)
      (Nat.choose_pos (hhn i l (mem_range.1 hl))))
    (h3.mono fun i => by
      rw [prod_const, card_range]
      calc (∏ j ∈ range (d i), Selector.mass (n i) (h i j)) ^ θd ≤ (3 ^ (d i * n i)) ^ θd :=
            Nat.pow_le_pow_left (prod_mass_le _ _ _) _
        _ = 3 ^ (d i * n i * θd) := (pow_mul _ _ _).symm)
  have he2 : b.Grain S fun i => θn * (d i * n i) := (Grain.wc θn).mul (hd.mul hn)
  have he2S : Small S fun i => θn * (d i * n i) := ((Small.const _ θn).mul (hdS.mul hnS))
  have hT := Grain.twoPow he2 he2S h2
  have he3 : b.Grain S fun i => d i * n i * θd := (hd.mul hn).mul (Grain.wc θd)
  have he3S : Small S fun i => d i * n i * θd := (hdS.mul hnS).mul (Small.const _ θd)
  have hT3 := powG 3 (by norm_num) he3 he3S h3
  exact (hT3.cmp ((hPθ.mul hT).add (Grain.wc 1))).congr fun i => by
    unfold heavyW
    rw [prod_const, card_range]

end Grains

end

end Cube.SurvivorWord
