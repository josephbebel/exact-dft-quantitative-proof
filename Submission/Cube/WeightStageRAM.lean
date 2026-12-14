import Submission.Cube.WeightTablesRAM

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The weight solve on the machine: word and scalar derivations

Phase B, step B6b-3 (`notes/dft-phaseB-design.md`, "Status B6b", plan items 1–3). `Dry`
derivations, on any bench, of the machine functions of `Cube.WeightTables`:

* words: `npowG` (`x^e`), `digitG` (box digits), `massOrdG` (the decreasing-mass order, a loop
  on `(massStart, massOrd)` with the integer form `elW` of `extendLeft`), `krawPosG`/`krawNegG`;
* scalars: `ktD` (Krawtchouk entries as numeral differences), `entryD` (system entries, a
  product loop over the `d` blocks);
* `outG`: the solved table `Tape.tab N (outC …)`: row and column lists by `filter_dry`, the
  system and right-side tapes, Gram table, elimination (`Cube.WeightElim`), `Mᵀy` and the
  antisymmetrization. Every `inv` is a pivot of the Gram elimination or `2⁻¹`.

Sizes: a bound `U` with `Small S U`, `Small size U` dominates `(n+1)^d`, `4^n`, `3^(dn)`
(`Sz`). The cost is `poly(S)`. -/

namespace Cube.WeightStage
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Selector Selector.Solve Selector.BoxIndex Cube.WeightElim Cube.WeightTables
open Multiscale.PlanCanParams (grain_sub grain_lift chooseG)

noncomputable section

/-! ## Pure word facts -/

/-- `extendLeft` as a word. -/
def elW (n l k : ℕ) : ℕ :=
  (if 0 < l then 1 else 0) * (1 - (1 - (if n < l + k + 1 then 1 else 0)) *
    (1 - (if mass n (l + k + 1) < mass n (l - 1) + 1 then 1 else 0)))

theorem elW_eq (n l k : ℕ) : elW n l k = if extendLeft n l k then 1 else 0 := by
  unfold elW extendLeft
  by_cases h1 : 0 < l <;> by_cases h2 : n < l + k + 1 <;>
    by_cases h3 : mass n (l + k + 1) < mass n (l - 1) + 1 <;> simp [h1, h2, h3] <;> omega

/-- The greedy state `(massStart, massOrd)`. -/
def msPair (n k : ℕ) : ℕ × ℕ := (massStart n k, massOrd n k)

theorem msPair_succ (n k : ℕ) : msPair n (k + 1) =
    if elW n (msPair n k).1 k = 0 then ((msPair n k).1, (msPair n k).1 + k + 1)
    else ((msPair n k).1 - 1, (msPair n k).1 - 1) := by
  simp only [msPair, massStart, massOrd, elW_eq]
  by_cases h : extendLeft n (massStart n k) k <;> simp [h]

theorem mode_le' (n : ℕ) : mode n ≤ n + 1 := by unfold mode; omega

theorem massStart_le' (n k : ℕ) : massStart n k ≤ n + 1 := (massStart_le_mode k).trans (mode_le' n)

theorem two_pow_le_four (n : ℕ) : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n

theorem krawPos_le (n h u : ℕ) (hh : h ≤ n) (hu : u ≤ n) : krawPos n h u ≤ 4 ^ n := by
  have hterm : ∀ a, h.choose a * (n - h).choose (u - a) ≤ 2 ^ n := fun a => by
    calc h.choose a * (n - h).choose (u - a) ≤ 2 ^ h * 2 ^ (n - h) :=
          Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
      _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  unfold krawPos
  calc ∑ a ∈ range (u + 1), (if a % 2 = 0 then h.choose a * (n - h).choose (u - a) else 0)
      ≤ ∑ _a ∈ range (u + 1), 2 ^ n := sum_le_sum fun a _ => by split_ifs <;> simp [hterm a]
    _ = (u + 1) * 2 ^ n := by simp
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ ((Nat.succ_le_succ hu).trans (Nat.lt_two_pow_self))
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

theorem krawNeg_le (n h u : ℕ) (hh : h ≤ n) (hu : u ≤ n) : krawNeg n h u ≤ 4 ^ n := by
  have hterm : ∀ a, h.choose a * (n - h).choose (u - a) ≤ 2 ^ n := fun a => by
    calc h.choose a * (n - h).choose (u - a) ≤ 2 ^ h * 2 ^ (n - h) :=
          Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
      _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  unfold krawNeg
  calc ∑ a ∈ range (u + 1), (if a % 2 = 1 then h.choose a * (n - h).choose (u - a) else 0)
      ≤ ∑ _a ∈ range (u + 1), 2 ^ n := sum_le_sum fun a _ => by split_ifs <;> simp [hterm a]
    _ = (u + 1) * 2 ^ n := by simp
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ ((Nat.succ_le_succ hu).trans (Nat.lt_two_pow_self))
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

/-! ## Size hypotheses -/

section Sizes
variable {κ : Type} {q : Bench false κ} {Q : κ → ℕ}

/-- The size hypotheses of the weight stage on a bench: `n, d` are words, and `U` (small in
both measures) dominates `(n+1)^d`, `4^n`, `3^(dn)`. -/
structure Sz (q : Bench false κ) (Q : κ → ℕ) (n d U : κ → ℕ) : Prop where
  hn : q.Grain Q n
  hd : q.Grain Q d
  hUS : Small Q U
  hUB : Small q.size U
  hn1 : ∀ e, 1 ≤ n e
  hN : ∀ e, (n e + 1) ^ d e ≤ U e
  h4 : ∀ e, 4 ^ n e ≤ U e
  h3 : ∀ e, 3 ^ (d e * n e) ≤ U e

variable {n d U : κ → ℕ}

theorem Sz.transfer {μ : Type} {q' : Bench false μ} {f : μ → κ} (z : Sz q Q n d U)
    (g : q'.Instant q f) : Sz q' (fun e => Q (f e)) (fun e => n (f e)) (fun e => d (f e))
      (fun e => U (f e)) :=
  ⟨Grain.transfer z.hn g, Grain.transfer z.hd g, z.hUS.reindex f, (z.hUB.reindex f).trans g.covers,
    fun e => z.hn1 (f e), fun e => z.hN (f e), fun e => z.h4 (f e), fun e => z.h3 (f e)⟩

theorem Sz.scan (z : Sz q Q n d U) (m : κ → ℕ) :
    Sz (q.scan m) (fun e => Q e.i) (fun e => n e.i) (fun e => d e.i) (fun e => U e.i) :=
  z.transfer (Instant.scan q m)

theorem n_lt_four (k : ℕ) : k < 4 ^ k :=
  lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_four k)

theorem d_le_N (n d : ℕ) (hn : 1 ≤ n) : d ≤ (n + 1) ^ d :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) d)

theorem Sz.nS (z : Sz q Q n d U) : Small Q n :=
  z.hUS.mono fun e => (n_lt_four _).le.trans (z.h4 e)
theorem Sz.nB (z : Sz q Q n d U) : Small q.size n :=
  z.hUB.mono fun e => (n_lt_four _).le.trans (z.h4 e)
theorem Sz.NS (z : Sz q Q n d U) : Small Q fun e => (n e + 1) ^ d e := z.hUS.mono z.hN
theorem Sz.NB (z : Sz q Q n d U) : Small q.size fun e => (n e + 1) ^ d e := z.hUB.mono z.hN
theorem Sz.dS (z : Sz q Q n d U) : Small Q d :=
  z.NS.mono fun e => d_le_N _ _ (z.hn1 e)
theorem Sz.fourB (z : Sz q Q n d U) : Small q.size fun e => 4 ^ n e := z.hUB.mono z.h4
theorem Sz.fourS (z : Sz q Q n d U) : Small Q fun e => 4 ^ n e := z.hUS.mono z.h4
theorem Sz.twoB (z : Sz q Q n d U) : Small q.size fun e => 2 ^ n e :=
  z.fourB.mono fun e => two_pow_le_four _

theorem Sz.NG (z : Sz q Q n d U) : q.Grain Q fun e => (n e + 1) ^ d e :=
  (Cube.SurvivorWord.prodG z.hd z.dS (fun e _ => n e + 1) (grain_lift (z.hn.add (Grain.wc 1))).dry
    (fun _ _ _ => by omega) (z.NB.mono fun e => by rw [prod_const, card_range])).congr
    fun e => by rw [prod_const, card_range]

end Sizes

/-! ## Words -/

section Words
variable {κ : Type} {q : Bench false κ} {Q : κ → ℕ} {n d U : κ → ℕ}

/-- Variable-base powers. -/
theorem npowG {x e : κ → ℕ} (hx : q.Grain Q x) (he : q.Grain Q e) (heS : Small Q e)
    (hpos : ∀ i, 1 ≤ x i) (hs : Small q.size fun i => x i ^ e i) :
    q.Grain Q fun i => x i ^ e i :=
  (Cube.SurvivorWord.prodG he heS (fun i _ => x i) (grain_lift hx).dry (fun i _ _ => hpos i)
    (hs.mono fun i => by rw [prod_const, card_range])).congr fun i => by rw [prod_const, card_range]

/-- **Box digits.** -/
theorem digitG (z : Sz q Q n d U) {c i : κ → ℕ} (hc : q.Grain Q c) (hi : q.Grain Q i) :
    q.Grain Q fun e => digit (n e) (d e) (c e) (i e) := by
  have pw := npowG (z.hn.add (Grain.wc 1)) (grain_sub (grain_sub z.hd (Grain.wc 1)) hi)
    (z.dS.mono fun _ => by omega) (fun _ => by omega)
    (z.NB.mono fun e => Nat.pow_le_pow_right (by omega) (by omega))
  exact ((hc.div pw).residue (z.hn.add (Grain.wc 1))).congr fun e => rfl

theorem digit_le (n d c i : ℕ) : digit n d c i ≤ n := by
  unfold digit; exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))

/-- Masses `2^h C(n,h)`. -/
theorem massG {h : κ → ℕ} (hn : q.Grain Q n) (hh : q.Grain Q h) (hhS : Small Q h)
    (h2h : Small q.size fun e => 2 ^ h e) (h2n : Small q.size fun e => 2 ^ n e) :
    q.Grain Q fun e => mass (n e) (h e) :=
  ((Grain.twoPow hh hhS h2h).mul (chooseG hn hh hhS h2n)).congr fun _ => rfl

/-- **The decreasing-mass order** at a position `j ≤ n`. -/
theorem massOrdG (z : Sz q Q n d U) {j : κ → ℕ} (hj : q.Grain Q j) (hjn : ∀ e, j e ≤ n e) :
    q.Grain Q fun e => massOrd (n e) (j e) := by
  let c := q.climbs j (p w w) fun e k => msPair (n e) k
  have ins : c.Instant q During.i := Instant.climbs q j _
  have zc := z.transfer ins
  have tok : c.Dry (fun e => Q e.i) (p w w) fun e => msPair (n e.i) e.j :=
    Dry.token (t := p w w) q j Q fun e k => msPair (n e) k
  have hjS : Small Q j := z.nS.mono hjn
  have hsle : ∀ e : During j, (msPair (n e.i) e.j).1 ≤ n e.i := fun e =>
    (massStart_le_mode _).trans (mode_le _ (z.hn1 e.i))
  have s : c.Grain (fun e => Q e.i) fun e => (msPair (n e.i) e.j).1 :=
    ⟨Dry.fst tok, zc.nB.mono hsle⟩
  have kk : c.Grain (fun e => Q e.i) During.j := strideG hj _
  have nn := zc.hn
  have h1 := (s.add kk).add (Grain.wc 1)
  have h1le : ∀ e : During j, (msPair (n e.i) e.j).1 + e.j + 1 ≤ 2 * n e.i + 1 := fun e => by
    have h0 := hsle e; have h2 := e.hj; have h3 := hjn e.i; omega
  have h1S : Small (fun e : During j => Q e.i) fun e => (msPair (n e.i) e.j).1 + e.j + 1 :=
    ((zc.nS.mul (Small.const _ 2)).add (Small.const _ 1)).mono fun e => by
      have := h1le e; omega
  have two4 : ∀ m : ℕ, 2 ^ (2 * m + 1) = 2 * 4 ^ m := fun m => by
    rw [pow_succ, pow_mul]; norm_num; ring
  have h1B : Small c.size fun e => 2 ^ ((msPair (n e.i) e.j).1 + e.j + 1) :=
    (zc.fourB.mul (Small.const _ 2)).mono fun e => by
      calc 2 ^ ((msPair (n e.i) e.j).1 + e.j + 1) ≤ 2 ^ (2 * n e.i + 1) :=
            Nat.pow_le_pow_right (by norm_num) (h1le e)
        _ = 4 ^ n e.i * 2 := by rw [two4]; ring
  have m1 := massG nn h1 h1S h1B zc.twoB
  have h2 := grain_sub s (Grain.wc 1)
  have h2S : Small (fun e : During j => Q e.i) fun e => (msPair (n e.i) e.j).1 - 1 :=
    zc.nS.mono fun e => by have := hsle e; omega
  have h2B : Small c.size fun e => 2 ^ ((msPair (n e.i) e.j).1 - 1) :=
    zc.twoB.mono fun e => Nat.pow_le_pow_right (by norm_num) (by have := hsle e; omega)
  have m2 := massG nn h2 h2S h2B zc.twoB
  have el := ((Grain.cmp (Grain.wc 0) s).mul (grain_sub (Grain.wc 1)
    ((grain_sub (Grain.wc 1) (Grain.cmp nn h1)).mul
      (grain_sub (Grain.wc 1) (Grain.cmp m1 (m2.add (Grain.wc 1)))))))
  have step := Dry.branch el.dry (Dry.pair s.dry h1.dry) (Dry.pair h2.dry h2.dry)
  have mo := (Grain.wc 2).mul z.hn |>.add (Grain.wc 2) |>.div (Grain.wc 3)
  have loop := cycleG hj hjS (fun e k => msPair (n e) k)
    (Dry.congr (Dry.pair mo.dry mo.dry) fun e => rfl)
    (Dry.congr step fun e => (msPair_succ _ _).symm)
  exact ⟨Dry.snd loop, z.nB.mono fun e => massOrd_le (z.hn1 e) _ (hjn e)⟩

/-- The two halves of the Krawtchouk convolution. -/
theorem krawPosG (z : Sz q Q n d U) {h u : κ → ℕ} (hh : q.Grain Q h) (hu : q.Grain Q u)
    (hhn : ∀ e, h e ≤ n e) (hun : ∀ e, u e ≤ n e) :
    q.Grain Q fun e => krawPos (n e) (h e) (u e) := by
  have hu1 := hu.add (Grain.wc 1)
  have hu1S : Small Q fun e => u e + 1 := (z.nS.add (Small.const _ 1)).mono fun e => by
    have := hun e; omega
  have zs := z.scan fun e => u e + 1
  have a := chopG hu1
  have aS : Small (fun e : During fun e => u e + 1 => Q e.i) During.j :=
    (hu1S.reindex During.i).mono fun e => e.hj.le
  have hh' := grain_lift (n := fun e => u e + 1) hh
  have hu' := grain_lift (n := fun e => u e + 1) hu
  have c1 := chooseG hh' a aS (zs.twoB.mono fun e => Nat.pow_le_pow_right (by norm_num) (hhn e.i))
  have c2 := chooseG (grain_sub zs.hn hh') (grain_sub hu' a) ((hu1S.reindex During.i).mono
    fun e => by omega) (zs.twoB.mono fun e => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have body := Dry.branch (a.residue (Grain.wc 2)).dry (c1.mul c2).dry (Dry.wc 0)
  exact (Multiscale.PlanCanParams.sumG hu1 hu1S _ body
    (z.fourB.mono fun e => krawPos_le _ _ _ (hhn e) (hun e))).congr fun e => rfl

theorem krawNegG (z : Sz q Q n d U) {h u : κ → ℕ} (hh : q.Grain Q h) (hu : q.Grain Q u)
    (hhn : ∀ e, h e ≤ n e) (hun : ∀ e, u e ≤ n e) :
    q.Grain Q fun e => krawNeg (n e) (h e) (u e) := by
  have hu1 := hu.add (Grain.wc 1)
  have hu1S : Small Q fun e => u e + 1 := (z.nS.add (Small.const _ 1)).mono fun e => by
    have := hun e; omega
  have zs := z.scan fun e => u e + 1
  have a := chopG hu1
  have aS : Small (fun e : During fun e => u e + 1 => Q e.i) During.j :=
    (hu1S.reindex During.i).mono fun e => e.hj.le
  have hh' := grain_lift (n := fun e => u e + 1) hh
  have hu' := grain_lift (n := fun e => u e + 1) hu
  have c1 := chooseG hh' a aS (zs.twoB.mono fun e => Nat.pow_le_pow_right (by norm_num) (hhn e.i))
  have c2 := chooseG (grain_sub zs.hn hh') (grain_sub hu' a) ((hu1S.reindex During.i).mono
    fun e => by omega) (zs.twoB.mono fun e => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have body := Dry.branch (grain_sub (Grain.wc 1) (a.residue (Grain.wc 2))).dry (c1.mul c2).dry
    (Dry.wc 0)
  exact (Multiscale.PlanCanParams.sumG hu1 hu1S (fun e a => if a % 2 = 1 then
      (h e).choose a * (n e - h e).choose (u e - a) else 0)
    (Dry.congr body fun e => by
      rcases Nat.mod_two_eq_zero_or_one e.j with h | h <;> simp [h])
    (z.fourB.mono fun e => krawNeg_le _ _ _ (hhn e) (hun e))).congr fun e => rfl

/-- **Krawtchouk entries** as scalars. -/
theorem ktD (z : Sz q Q n d U) {h u : κ → ℕ} (hh : q.Grain Q h) (hu : q.Grain Q u)
    (hhn : ∀ e, h e ≤ n e) (hun : ∀ e, u e ≤ n e) :
    q.Dry Q sc fun e => kt (n e) (h e) (u e) :=
  PolyCan.sub
    (Multiscale.PlanStageSpectra.numeralG (krawPosG z hh hu hhn hun)
      (z.fourS.mono fun e => krawPos_le _ _ _ (hhn e) (hun e)))
    (Multiscale.PlanStageSpectra.numeralG (krawNegG z hh hu hhn hun)
      (z.fourS.mono fun e => krawNeg_le _ _ _ (hhn e) (hun e)))

/-- **System entries**: a product loop over the `d` blocks. -/
theorem entryD (z : Sz q Q n d U) {r c : κ → ℕ} (hr : q.Grain Q r) (hc : q.Grain Q c) :
    q.Dry Q sc fun e => entry (n e) (d e) (r e) (c e) := by
  have zs := z.scan d
  have i := chopG z.hd
  have dr := digitG zs (grain_lift hr) i
  have dc := digitG zs (grain_lift hc) i
  have mo := massOrdG zs dr fun e => digit_le _ _ _ _
  have k := ktD zs mo dc (fun e => massOrd_le (z.hn1 e.i) _ (digit_le _ _ _ _))
    (fun e => digit_le _ _ _ _)
  exact cprodG z.hd z.dS _ k

end Words

/-! ## The stage -/

theorem getD_filter_range_le (N : ℕ) (P : ℕ → Bool) (r : ℕ) :
    ((List.range N).filter P).getD r 0 ≤ N := by
  by_cases h : r < ((List.range N).filter P).length
  · rw [List.getD_eq_getElem _ _ h]
    have := List.getElem_mem h
    exact (List.mem_range.1 (List.mem_filter.1 this).1).le
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem rowL_le (θn θd n d r : ℕ) : (rowL θn θd n d).getD r 0 ≤ (n + 1) ^ d :=
  getD_filter_range_le _ _ r

theorem colL_le (n d : ℕ) (B : (Fin d → ℕ) → Bool) (r : ℕ) :
    (colL n d B).getD r 0 ≤ (n + 1) ^ d :=
  getD_filter_range_le _ _ r

theorem two_inv {κ : Type} {q : Bench false κ} {Q : κ → ℕ} : q.Dry Q sc fun _ => (2 : ℂ)⁻¹ :=
  PolyCan.inv (Dry.congr (PolyCan.add (cl := .scalar) Dry.one Dry.one) fun _ => one_add_one_eq_two)
    fun _ => two_ne_zero

section Stage
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ} {n d U : ι → ℕ}

/-- **The row list** (heavy `massOrd` types), by the survivor word `heavyW`. -/
theorem rowsD (z : Sz b S n d U) (θn θd : ℕ) (hθd : 1 ≤ θd) :
    b.Dry S (a w) (fun i => Multiscale.PlanCanList.ofList 0 (rowL θn θd (n i) (d i))) ∧
      b.Grain S (fun i => (rowL θn θd (n i) (d i)).length) := by
  have NN := z.NG
  have NS := z.NS
  have zs := z.scan fun i => (n i + 1) ^ d i
  have zss := zs.scan fun e => d e.i
  have c := chopG NN
  have i := chopG zs.hd
  have dg := digitG zss (grain_lift c) i
  have mo := massOrdG zss dg fun e => digit_le _ _ _ _
  have hv := Cube.SurvivorWord.heavyG θn θd hθd
    (h := fun e i' => massOrd (n e.i) (digit (n e.i) (d e.i) e.j i')) zs.hn zs.nS zs.hd zs.dS mo
    (zss.nS.mono fun e => massOrd_le (zss.hn1 e) _ (digit_le _ _ _ _))
    (fun e j _ => massOrd_le (zs.hn1 e) _ (digit_le _ _ _ _)) zs.twoB
    ((zs.hUB.pow θd).mono fun e => by rw [pow_mul]; exact Nat.pow_le_pow_left (zs.h3 e) _)
    ((zs.hUB.pow θn).mono fun e => by
      rw [mul_comm θn, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by norm_num) _).trans (zs.h3 e)) _)
  have hP : ∀ e : During fun i => (n i + 1) ^ d i,
      rowP θn θd (n e.i) (d e.i) e.j = true ↔
        Cube.SurvivorWord.heavyW θn θd (n e.i) (d e.i)
          (fun i' => massOrd (n e.i) (digit (n e.i) (d e.i) e.j i')) ≠ 0 := fun e => by
    rw [Cube.SurvivorWord.heavyW_iff, rowP, decide_eq_true_iff]; rfl
  refine ⟨Dry.congr (Multiscale.PlanCanList.filter_dry NN NS (fun i => rowP θn θd (n i) (d i)) _
    (fun _ c => c) hv.dry hP c.dry) fun i => by rw [List.map_id']; rfl, ?_⟩
  exact (Multiscale.PlanCanList.count_grain NN NS (fun i => rowP θn θd (n i) (d i)) _ hv.dry
    hP).congr fun i => List.countP_eq_length_filter

/-- **The column list** from the band tape. -/
theorem colsD (z : Sz b S n d U) (B : (i : ι) → (Fin (d i) → ℕ) → Bool)
    (hBT : b.Dry S (a w) fun i => Tape.tab ((n i + 1) ^ d i)
      fun c => if B i (dig (n i) (d i) c) then 1 else 0) :
    b.Dry S (a w) (fun i => Multiscale.PlanCanList.ofList 0 (colL (n i) (d i) (B i))) ∧
      b.Grain S (fun i => (colL (n i) (d i) (B i)).length) := by
  have NN := z.NG
  have NS := z.NS
  have c := chopG NN
  have lk := Dry.look (Dry.transfer hBT (Instant.scan b fun i => (n i + 1) ^ d i)) c.dry
  have hP : ∀ e : During fun i => (n i + 1) ^ d i,
      B e.i (dig (n e.i) (d e.i) e.j) = true ↔
        (Tape.tab ((n e.i + 1) ^ d e.i) fun c => if B e.i (dig (n e.i) (d e.i) c) then 1 else 0).look
          e.j w.blank ≠ 0 := fun e => by
    change _ ↔ (Tape.tab _ _).look e.j 0 ≠ 0
    rw [Tape.look_tab, if_pos e.hj]
    cases B e.i (dig (n e.i) (d e.i) e.j) <;> simp
  refine ⟨Dry.congr (Multiscale.PlanCanList.filter_dry NN NS
    (fun i c => B i (dig (n i) (d i) c)) _ (fun _ c => c) lk hP c.dry) fun i => by
      rw [List.map_id']; rfl, ?_⟩
  exact (Multiscale.PlanCanList.count_grain NN NS (fun i c => B i (dig (n i) (d i) c)) _ lk
    hP).congr fun i => List.countP_eq_length_filter

/-- **The weight stage**: the solved table over the box positions, given the band word and the
base-weight word as tapes over the box, and nonzero pivots of the Gram elimination. -/
theorem outG (z : Sz b S n d U) (θn θd : ℕ) (hθd : 1 ≤ θd)
    (B : (i : ι) → (Fin (d i) → ℕ) → Bool) (x₀ : (i : ι) → (Fin (d i) → ℕ) → ℚ)
    (hBT : b.Dry S (a w) fun i => Tape.tab ((n i + 1) ^ d i)
      fun c => if B i (dig (n i) (d i) c) then 1 else 0)
    (xw : ι → ℕ → ℕ) (hXT : b.Dry S (a w) fun i => Tape.tab ((n i + 1) ^ d i) (xw i))
    (hxw : ∀ i c, c < (n i + 1) ^ d i → x₀ i (dig (n i) (d i) c) = (xw i c : ℚ) / 2)
    (hxw2 : ∀ i c, xw i c ≤ 2)
    (hp : ∀ i, ∀ k < (rowL θn θd (n i) (d i)).length,
      pivot (gram (colL (n i) (d i) (B i)).length (sysC θn θd (n i) (d i) (B i))) k ≠ 0) :
    b.Dry S (a sc) fun i => Tape.tab ((n i + 1) ^ d i) (outC θn θd (n i) (d i) (B i) (x₀ i)) := by
  obtain ⟨rT, aG⟩ := rowsD z θn θd hθd
  obtain ⟨cT, bG⟩ := colsD z B hBT
  have NN := z.NG
  have NS := z.NS
  have aS : Small S fun i => (rowL θn θd (n i) (d i)).length :=
    NS.mono fun i => (List.length_filter_le _ _).trans (by simp)
  have bS : Small S fun i => (colL (n i) (d i) (B i)).length :=
    NS.mono fun i => (List.length_filter_le _ _).trans (by simp)
  have hxv : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι} (_ : q.Instant b f) {c : κ → ℕ}
      (_ : q.Grain (fun e => S (f e)) c) (_ : ∀ e, c e < (n (f e) + 1) ^ d (f e)),
      q.Dry (fun e => S (f e)) sc fun e => xv (n (f e)) (d (f e)) (x₀ (f e)) (c e) := by
    intro κ q f g c hc hcN
    have hle : ∀ e p, (Tape.tab ((n (f e) + 1) ^ d (f e)) (xw (f e))).look p 0 ≤ 2 := fun e p => by
      rw [Tape.look_tab]; split_ifs
      · exact hxw2 _ _
      · exact Nat.zero_le _
    have hw := Multiscale.PlanStageSpectra.lookG (Dry.transfer hXT g) hc.dry (fun _ => 2)
      (Small.const _ 2) hle
    refine Dry.congr (Dry.mul (Multiscale.PlanStageSpectra.numeralG hw
      ((Small.const _ 2).mono fun e => hle e _)) two_inv) fun e => ?_
    rw [Tape.look_tab, if_pos (hcN e), xv, hxw _ _ (hcN e)]
    push_cast; ring
  have hrow : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι} (_ : q.Instant b f) {r : κ → ℕ}
      (_ : q.Grain (fun e => S (f e)) r),
      q.Grain (fun e => S (f e)) fun e => (rowL θn θd (n (f e)) (d (f e))).getD (r e) 0 := by
    intro κ q f g r hr
    exact (Multiscale.PlanStageSpectra.lookG (Dry.transfer rT g) hr.dry _ (z.transfer g).NB
      fun e p => by rw [Multiscale.PlanCanList.ofList_look]; exact rowL_le _ _ _ _ _).congr
      fun e => Multiscale.PlanCanList.ofList_look _ _ _
  have hcol : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι} (_ : q.Instant b f) {r : κ → ℕ}
      (_ : q.Grain (fun e => S (f e)) r),
      q.Grain (fun e => S (f e)) fun e => (colL (n (f e)) (d (f e)) (B (f e))).getD (r e) 0 := by
    intro κ q f g r hr
    exact (Multiscale.PlanStageSpectra.lookG (Dry.transfer cT g) hr.dry _ (z.transfer g).NB
      fun e p => by rw [Multiscale.PlanCanList.ofList_look]; exact colL_le _ _ _ _).congr
      fun e => Multiscale.PlanCanList.ofList_look _ _ _
  -- the system tape
  have sysT : b.Dry S (a sc) fun i =>
      rect (rowL θn θd (n i) (d i)).length (colL (n i) (d i) (B i)).length
        (sysC θn θd (n i) (d i) (B i)) := by
    have n2 := aG.mul bG
    have g := Instant.scan b fun i => (rowL θn θd (n i) (d i)).length *
      (colL (n i) (d i) (B i)).length
    have e := chopG n2
    have bb := Grain.transfer bG g
    exact Dry.congr (arrayG (t := sc) n2 (aS.mul bS) _
      (entryD (z.transfer g) (hrow g (e.div bb)) (hcol g (e.residue bb)))) fun i => rfl
  -- the right side
  have rhsT : b.Dry S (a sc) fun i =>
      vec (rowL θn θd (n i) (d i)).length (rhsC θn θd (n i) (d i) (x₀ i)) := by
    have g1 := Instant.scan b fun i => (rowL θn θd (n i) (d i)).length
    have r := hrow g1 (chopG aG)
    have z1 := z.transfer g1
    have g2 := Instant.next (Instant.scan _ fun e => (n e.i + 1) ^ d e.i) g1
    have c := chopG z1.NG
    have term := Dry.mul (hxv g2 c fun e => e.hj)
      (entryD (z.transfer g2) (grain_lift (n := fun e => (n e.i + 1) ^ d e.i) r) c)
    have sum := csumG z1.NG z1.NS (fun e c => xv (n e.i) (d e.i) (x₀ e.i) c *
      entry (n e.i) (d e.i) ((rowL θn θd (n e.i) (d e.i)).getD e.j 0) c) term
    exact arrayG (t := sc) aG aS (fun i r => rhsC θn θd (n i) (d i) (x₀ i) r)
      (Dry.congr (PolyCan.sub (PolyCan.zero (cl := .scalar)) sum) fun e => by
        simp only [rhsC, zero_sub])
  -- Gram table and elimination
  have gT := gramG aG aS bG bS _ sysT
  have yT := solveG aG aS _ _ gT rhsT hp
  -- `Mᵀ y` at a box position
  have hF : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι} (_ : q.Instant b f) {c : κ → ℕ}
      (_ : q.Grain (fun e => S (f e)) c),
      q.Dry (fun e => S (f e)) sc fun e =>
        FC θn θd (n (f e)) (d (f e)) (B (f e)) (x₀ (f e)) (c e) := by
    intro κ q f g c hc
    have aq := Grain.transfer aG g
    have g2 := Instant.next (Instant.scan q fun e => (rowL θn θd (n (f e)) (d (f e))).length) g
    have j := chopG aq
    have term := Dry.mul (entryD (z.transfer g2) (hrow g2 j) (grain_lift hc))
      (lookD (Dry.transfer yT g2) j)
    refine Dry.congr (csumG aq (aS.reindex f) (fun e j =>
      entry (n (f e)) (d (f e)) ((rowL θn θd (n (f e)) (d (f e))).getD j 0) (c e) *
        (vec (rowL θn θd (n (f e)) (d (f e))).length
          (solve (rowL θn θd (n (f e)) (d (f e))).length
            (gram (colL (n (f e)) (d (f e)) (B (f e))).length (sysC θn θd (n (f e)) (d (f e)) (B (f e))))
            (rhsC θn θd (n (f e)) (d (f e)) (x₀ (f e))))).look j 0) term) fun e => ?_
    unfold FC
    refine sum_congr rfl fun r hr => ?_
    rw [vec_look _ _ (mem_range.1 hr)]
    rfl
  -- the output table
  have g1 := Instant.scan b fun i => (n i + 1) ^ d i
  have c := chopG NN
  have cc := grain_sub (grain_sub (Grain.transfer NN g1) (Grain.wc 1)) c
  have bw := Dry.look (Dry.transfer hBT g1) c.dry
  have x := hxv g1 c fun e => e.hj
  have body := Dry.branch bw x (PolyCan.add x (Dry.mul (PolyCan.sub (hF g1 c) (hF g1 cc)) two_inv))
  refine Dry.congr (arrayG (t := sc) NN NS (fun i c => if (if B i (dig (n i) (d i) c) then 1 else 0) = 0
      then xv (n i) (d i) (x₀ i) c else xv (n i) (d i) (x₀ i) c +
        (FC θn θd (n i) (d i) (B i) (x₀ i) c -
          FC θn θd (n i) (d i) (B i) (x₀ i) ((n i + 1) ^ d i - 1 - c)) * 2⁻¹)
    (Dry.congr body fun e => by rw [Tape.look_tab, if_pos e.hj])) fun i => ?_
  refine Multiscale.PlanCanList.tab_congr fun c _ => ?_
  unfold outC
  cases B i (dig (n i) (d i) c) <;> simp

theorem gram_sysC (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) :
    gram (colL n d B).length (sysC θn θd n d B) = fun r s =>
      ((gram ((boxList d n).filter B).length (sysM n (massOrd n) (cutRows θn θd n)
        ((boxList d n).filter B)) r s : ℚ) : ℂ) := by
  rw [length_colL, sysC_eq, gram_cast]

/-- **The weight stage with its specification**: the machine table at box position `c` is the
complex cast of `solvedWeight` at the type `dig c` (rows `cutRows`, columns the box filtered by
the band test). The pivots are those of the rational Gram elimination (`cut_pivot_complex_ne_zero`
supplies them for the cube's `cutWeight`). -/
theorem solvedG (z : Sz b S n d U) (θn θd : ℕ) (hθd : 1 ≤ θd)
    (B : (i : ι) → (Fin (d i) → ℕ) → Bool) (x₀ : (i : ι) → (Fin (d i) → ℕ) → ℚ)
    (hB : ∀ i (u : Fin (d i) → ℕ), (∀ j, u j ≤ n i) → B i (compl (n i) u) = B i u)
    (hBT : b.Dry S (a w) fun i => Tape.tab ((n i + 1) ^ d i)
      fun c => if B i (dig (n i) (d i) c) then 1 else 0)
    (xw : ι → ℕ → ℕ) (hXT : b.Dry S (a w) fun i => Tape.tab ((n i + 1) ^ d i) (xw i))
    (hxw : ∀ i c, c < (n i + 1) ^ d i → x₀ i (dig (n i) (d i) c) = (xw i c : ℚ) / 2)
    (hxw2 : ∀ i c, xw i c ≤ 2)
    (hp : ∀ i, ∀ k < (cutRows (d := d i) θn θd (n i)).length,
      pivot (fun r s => ((gram ((boxList (d i) (n i)).filter (B i)).length
        (sysM (n i) (massOrd (n i)) (cutRows θn θd (n i)) ((boxList (d i) (n i)).filter (B i))) r s
          : ℚ) : ℂ)) k ≠ 0) :
    b.Dry S (a sc) fun i => Tape.tab ((n i + 1) ^ d i) fun c =>
      ((solvedWeight (n i) (massOrd (n i)) (cutRows θn θd (n i)) ((boxList (d i) (n i)).filter (B i))
        (x₀ i) (dig (n i) (d i) c) : ℚ) : ℂ) :=
  Dry.congr (outG z θn θd hθd B x₀ hBT xw hXT hxw hxw2 fun i k hk => by
      rw [gram_sysC]; exact hp i k (by rwa [← length_rowL]))
    fun i => Multiscale.PlanCanList.tab_congr fun c hc => outC_eq _ _ _ _ _ _ (hB i) c hc

end Stage

end

end Cube.WeightStage
