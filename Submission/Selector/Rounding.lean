import Submission.Selector.Allocation

/-!
# Rounding a fractional allocation to an integral one

entropy.md, "Band and capacity": scale the fractional allocation by `n`, floor every list
multiplicity, give the unused demand bare primary steps, and give the set-aside sites bare
steps. This file proves `RoundingStatement`.
-/

namespace Selector

open Finset

/-! ### Finiteness of short lists -/

/-- `Term s ≃ Fin s × Bool × Bool`. -/
def Term.equiv (s : ℕ) : Term s ≃ Fin s × Bool × Bool where
  toFun τ := (τ.site, τ.double, τ.neg)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (s : ℕ) : Fintype (Term s) := Fintype.ofEquiv _ (Term.equiv s).symm

theorem Term.card (s : ℕ) : Fintype.card (Term s) = 4 * s := by
  rw [Fintype.card_congr (Term.equiv s)]
  simp [Fintype.card_prod]; ring

/-- The finite set of lists of length at most `L`. -/
noncomputable def shortLists (s L : ℕ) : Finset (SignedList s) := by
  classical
  exact (range (L + 1)).biUnion fun l =>
    (univ : Finset (Fin l → Term s)).image List.ofFn

theorem mem_shortLists {s L : ℕ} {ℓ : SignedList s} (h : ℓ.length ≤ L) :
    ℓ ∈ shortLists s L := by
  classical
  unfold shortLists
  rw [mem_biUnion]
  refine ⟨ℓ.length, mem_range.mpr (Nat.lt_succ_of_le h), mem_image.mpr ⟨ℓ.get, mem_univ _, ?_⟩⟩
  exact List.ofFn_get ℓ

theorem geom_le (a : ℕ) : ∀ L : ℕ, ∑ l ∈ range (L + 1), a ^ l ≤ (a + 1) ^ L
  | 0 => by simp
  | L + 1 => by
    rw [sum_range_succ]
    have h1 := geom_le a L
    have h2 : a ^ (L + 1) ≤ a * (a + 1) ^ L := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    calc ∑ l ∈ range (L + 1), a ^ l + a ^ (L + 1) ≤ (a + 1) ^ L + a * (a + 1) ^ L :=
          Nat.add_le_add h1 h2
      _ = (a + 1) ^ (L + 1) := by ring

theorem card_shortLists (s L : ℕ) : (shortLists s L).card ≤ (4 * s + 1) ^ L := by
  classical
  unfold shortLists
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun l _ => card_image_le).trans ?_
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Term.card]
  exact geom_le _ L

/-! ### Embedding retained sites -/

variable {d d' : ℕ}

/-- Push a term on retained sites to all sites. -/
def Term.push (hd : d' ≤ d) (τ : Term d') : Term d := ⟨Fin.castLE hd τ.site, τ.double, τ.neg⟩

/-- Push a list on retained sites to all sites. -/
def pushList (hd : d' ≤ d) (ℓ : SignedList d') : SignedList d := ℓ.map (Term.push hd)

theorem value_push (hd : d' ≤ d) (w : Fin d → ℝ) (ℓ : SignedList d') :
    (pushList hd ℓ).value w = ℓ.value (fun j => w (Fin.castLE hd j)) := by
  unfold SignedList.value pushList
  rw [List.map_map]
  rfl

theorem use_push (hd : d' ≤ d) (ℓ : SignedList d') (j : Fin d') :
    (pushList hd ℓ).use (Fin.castLE hd j) = ℓ.use j := by
  unfold SignedList.use pushList
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun τ _ => ?_
  simp only [Function.comp, Term.push, Term.mult]
  congr 1
  simp [Fin.ext_iff]

theorem use_push_of_ge (hd : d' ≤ d) (ℓ : SignedList d') (j : Fin d) (hj : d' ≤ j.val) :
    (pushList hd ℓ).use j = 0 := by
  unfold SignedList.use pushList
  rw [List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
  have hne : (Term.push hd τ).site ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [Term.push] at this
    omega
  simp only [Function.comp, hne, ite_false]

/-- Sum of the multiplicities of a list. -/
def SignedList.mass {s : ℕ} (ℓ : SignedList s) : ℕ := (ℓ.map Term.mult).sum

theorem sum_use {s : ℕ} (ℓ : SignedList s) : ∑ j, ℓ.use j = ℓ.mass := by
  classical
  induction ℓ with
  | nil => simp [SignedList.use, SignedList.mass]
  | cons τ ℓ ih =>
    unfold SignedList.use SignedList.mass at *
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    congr 1
    rw [sum_ite_eq]; simp

theorem abs_value_le {s : ℕ} (f : Fin s → ℝ) (ε : ℝ) (hf : ∀ j, |f j| ≤ ε)
    (ℓ : SignedList s) : |ℓ.value f| ≤ ε * ℓ.mass := by
  induction ℓ with
  | nil => simp [SignedList.value, SignedList.mass]
  | cons τ ℓ ih =>
    unfold SignedList.value SignedList.mass at *
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    have hc : |((τ.coeff : ℤ) : ℝ)| = τ.mult := by
      unfold Term.coeff; split_ifs <;> simp
    rw [hc, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _) (Nat.cast_nonneg _)

theorem value_sub {s : ℕ} (f g : Fin s → ℝ) (ℓ : SignedList s) :
    ℓ.value f - ℓ.value g = ℓ.value (fun j => f j - g j) := by
  induction ℓ with
  | nil => simp [SignedList.value]
  | cons τ ℓ ih =>
    unfold SignedList.value at *
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]; ring

theorem value_smul {s : ℕ} (c : ℝ) (f : Fin s → ℝ) (ℓ : SignedList s) :
    c * ℓ.value f = ℓ.value (fun j => c * f j) := by
  induction ℓ with
  | nil => simp [SignedList.value]
  | cons τ ℓ ih =>
    unfold SignedList.value at *
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]; ring

/-- The per-list discrepancy estimate. -/
theorem step_discrepancy (hd : d' ≤ d) (t : Fin d' → ℝ) (w : Fin d → ℝ) (W η : ℝ) (hW : 0 ≤ W)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η) (i : Fin d') (ℓ : SignedList d') :
    |w (Fin.castLE hd i) - (pushList hd ℓ).value w| ≤
      η + W * |t i - ℓ.value t| + η * ℓ.mass := by
  rw [value_push]
  have h1 := hη i
  have h2 : |ℓ.value (fun j => W * t j - w (Fin.castLE hd j))| ≤ η * ℓ.mass :=
    abs_value_le _ η (fun j => by rw [abs_sub_comm]; exact hη j) ℓ
  have hsplit : w (Fin.castLE hd i) - ℓ.value (fun j => w (Fin.castLE hd j)) =
      (w (Fin.castLE hd i) - W * t i) + W * (t i - ℓ.value t) +
        ℓ.value (fun j => W * t j - w (Fin.castLE hd j)) := by
    rw [← value_sub, ← value_smul]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add h1 ?_)) h2
  rw [abs_mul, abs_of_nonneg hW]

/-! ### Building an integral allocation from any finite index type -/

/-- An integral allocation indexed by any finite type. -/
noncomputable def IntAllocation.ofFintype {d n : ℕ} {layer : Fin d → ℕ} {w : Fin d → ℝ}
    {k : Fin d → ℕ} {budget : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (primary : ι → Fin d) (list : ι → SignedList d)
    (hcount : ∀ i, (univ.filter fun x => primary x = i).card = k i)
    (hallowed : ∀ x, (list x).Allowed layer (primary x))
    (hcap : ∀ j, k j + ∑ x, (list x).use j ≤ n)
    (hdisc : ∑ x, |w (primary x) - (list x).value w| ≤ budget) :
    IntAllocation d n layer w k budget where
  M := Fintype.card ι
  primary s := primary ((Fintype.equivFin ι).symm s)
  list s := list ((Fintype.equivFin ι).symm s)
  count i := by
    rw [← hcount i, card_filter, card_filter]
    exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun x => if primary x = i then 1 else 0)
  allowed s := hallowed _
  capacity j := by
    rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun x => (list x).use j)]
    exact hcap j
  discrepancy := by
    rw [Equiv.sum_comp (Fintype.equivFin ι).symm
      (fun x => |w (primary x) - (list x).value w|)]
    exact hdisc

theorem sum_castLE_ite {d d' : ℕ} (hd : d' ≤ d) {M : Type*} [AddCommMonoid M] (f : Fin d' → M)
    (j : Fin d) :
    ∑ i : Fin d', (if Fin.castLE hd i = j then f i else 0) =
      if h : j.val < d' then f ⟨j.val, h⟩ else 0 := by
  classical
  split_ifs with h
  · rw [sum_eq_single ⟨j.val, h⟩]
    · simp
    · intro i _ hi
      have hne : Fin.castLE hd i ≠ j := fun he =>
        hi (Fin.ext (by have := congrArg Fin.val he; simpa using this))
      simp [hne]
    · intro h'; exact absurd (mem_univ _) h'
  · refine sum_eq_zero fun i _ => ?_
    have hne : Fin.castLE hd i ≠ j := fun he =>
      h (by have := congrArg Fin.val he; simp at this; omega)
    simp [hne]

/-! ### The rounding construction -/

section Construction

variable {d d' n : ℕ} {layer : Fin d' → ℕ} {t x : Fin d' → ℝ} {E : ℝ} {maxLen : ℕ}

/-- The floored scaled multiplicity `⌊n θ_i(ℓ)⌋`. -/
noncomputable def FracAllocation.fl (F : FracAllocation d' layer t x E maxLen) (n : ℕ)
    (i : Fin d') (ℓ : SignedList d') : ℕ :=
  ⌊(n : ℝ) * F.θ i ℓ⌋₊

/-- Number of non-bare steps at the retained site `i`. -/
noncomputable def FracAllocation.used (F : FracAllocation d' layer t x E maxLen) (n : ℕ)
    (i : Fin d') : ℕ :=
  ∑ ℓ ∈ (F.θ i).support, F.fl n i ℓ

/-- Number of non-bare steps at site `j` (zero at set-aside sites). -/
noncomputable def FracAllocation.usedAll (F : FracAllocation d' layer t x E maxLen) (n : ℕ)
    (j : Fin d) : ℕ :=
  if h : j.val < d' then F.used n ⟨j.val, h⟩ else 0

/-- The index type of the rounded steps: floored copies of each list, then bare steps. -/
abbrev FracAllocation.Idx (F : FracAllocation d' layer t x E maxLen) (n : ℕ) (k : Fin d → ℕ) :=
  (Σ i : Fin d', Σ ℓ : (F.θ i).support, Fin (F.fl n i ℓ)) ⊕
    (Σ j : Fin d, Fin (k j - F.usedAll n j))

end Construction

theorem sum_Idx {d d' n : ℕ} {layer : Fin d' → ℕ} {t x : Fin d' → ℝ} {E : ℝ} {maxLen : ℕ}
    (F : FracAllocation d' layer t x E maxLen) (k : Fin d → ℕ) {M : Type*} [AddCommMonoid M]
    (f : Fin d' → SignedList d' → M) (g : Fin d → M) :
    ∑ z : F.Idx n k, Sum.elim (fun a => f a.1 a.2.1.1) (fun b => g b.1) z =
      ∑ i, ∑ ℓ ∈ (F.θ i).support, F.fl n i ℓ • f i ℓ +
        ∑ j, (k j - F.usedAll n j) • g j := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, sum_const, card_univ,
    Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact sum_coe_sort (F.θ i).support (fun ℓ => F.fl n i ℓ • f i ℓ)

/-- **Rounding (fractional → integral)**, entropy.md "Band and capacity". -/
theorem roundingStatement : RoundingStatement := by
  intro d d' n hd layer t w k E W η maxLen hk hW hw1 hη hA
  classical
  obtain ⟨F⟩ := hA
  set emb : Fin d' → Fin d := Fin.castLE hd with hemb
  set layer' : Fin d → ℕ := fun j => if h : j.val < d' then layer ⟨j.val, h⟩ else 0
    with hlayer'
  have hlay : ∀ i, layer' (emb i) = layer i := fun i => by
    simp only [hlayer', hemb, Fin.val_castLE, i.2, dite_true]
  -- basic real facts
  have hnx : ∀ i, (n : ℝ) * ((k (emb i) : ℝ) / n) = k (emb i) := by
    intro i
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have := hk (emb i); rw [h0] at this ⊢; simp [Nat.le_zero.mp this]
    · field_simp
  have hdem : ∀ i, ∑ ℓ ∈ (F.θ i).support, F.θ i ℓ = (k (emb i) : ℝ) / n := F.demand
  have hfl_le : ∀ i ℓ, (F.fl n i ℓ : ℝ) ≤ n * F.θ i ℓ := fun i ℓ =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (F.nonneg i ℓ))
  have hfl_gt : ∀ i ℓ, (n : ℝ) * F.θ i ℓ < F.fl n i ℓ + 1 := fun i ℓ => Nat.lt_floor_add_one _
  have hused_le : ∀ i, F.used n i ≤ k (emb i) := by
    intro i
    have : (F.used n i : ℝ) ≤ k (emb i) := by
      rw [FracAllocation.used, Nat.cast_sum, ← hnx i, ← hdem i, mul_sum]
      exact sum_le_sum fun ℓ _ => hfl_le i ℓ
    exact_mod_cast this
  have hk_le : ∀ i, k (emb i) ≤ F.used n i + (F.θ i).support.card := by
    intro i
    have : (k (emb i) : ℝ) ≤ F.used n i + (F.θ i).support.card := by
      rw [FracAllocation.used, Nat.cast_sum, ← hnx i, ← hdem i, mul_sum, card_eq_sum_ones,
        Nat.cast_sum, ← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by push_cast; exact (hfl_gt i ℓ).le
    exact_mod_cast this
  have hsupp : ∀ i, (F.θ i).support.card ≤ (4 * d' + 1) ^ maxLen := fun i =>
    (card_le_card fun ℓ hℓ => mem_shortLists (F.short i ℓ hℓ)).trans (card_shortLists d' maxLen)
  have husedAll : ∀ j, F.usedAll n j ≤ k j := by
    intro j
    unfold FracAllocation.usedAll
    split_ifs with h
    · exact hused_le ⟨j.val, h⟩
    · exact Nat.zero_le _
  -- the steps
  let primary : F.Idx n k → Fin d := Sum.elim (fun a => emb a.1) (fun b => b.1)
  let list : F.Idx n k → SignedList d := Sum.elim (fun a => pushList hd a.2.1.1) (fun _ => [])
  refine ⟨IntAllocation.ofFintype primary list ?_ ?_ ?_ ?_⟩
  · -- count
    intro i0
    rw [card_eq_sum_ones, sum_filter]
    have := sum_Idx (n := n) F k (fun i _ => if emb i = i0 then (1 : ℕ) else 0)
      (fun j => if j = i0 then 1 else 0)
    simp only [primary]
    rw [show (∑ z : F.Idx n k, if Sum.elim (fun a => emb a.1) (fun b => b.1) z = i0 then 1 else 0)
        = ∑ z : F.Idx n k, Sum.elim (fun a => (fun i (_ : SignedList d') =>
            if emb i = i0 then (1 : ℕ) else 0) a.1 a.2.1.1)
          (fun b => (fun j => if j = i0 then 1 else 0) b.1) z from
        sum_congr rfl fun z _ => by cases z <;> rfl, this]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hin : ∀ i, (∑ ℓ ∈ (F.θ i).support, if emb i = i0 then F.fl n i ℓ else 0) =
        if emb i = i0 then F.used n i else 0 := fun i => by
      split_ifs <;> simp [FracAllocation.used]
    simp only [hin]
    rw [sum_castLE_ite hd (fun i => F.used n i) i0]
    exact Nat.add_sub_cancel' (husedAll i0)
  · -- allowed
    intro z
    cases z with
    | inl a =>
      intro τ hτ
      obtain ⟨τ0, hτ0, rfl⟩ := List.mem_map.mp hτ
      rcases F.allowed a.1 a.2.1.1 a.2.1.2 τ0 hτ0 with h2 | hl
      · exact Or.inl h2
      · right
        show layer' (emb a.1) < layer' (emb τ0.site)
        rw [hlay, hlay]; exact hl
    | inr b => intro τ hτ; simp [list] at hτ
  · -- capacity
    intro j
    have hs := sum_Idx (n := n) F k (fun _ ℓ => (pushList hd ℓ).use j) (fun _ => 0)
    rw [show (∑ z : F.Idx n k, (list z).use j) = ∑ z : F.Idx n k,
        Sum.elim (fun a => (fun _ ℓ => (pushList hd ℓ).use j) a.1 a.2.1.1)
          (fun b => (fun _ => (0 : ℕ)) b.1) z from
        sum_congr rfl fun z _ => by cases z <;> rfl, hs]
    simp only [smul_eq_mul, mul_zero, sum_const_zero, add_zero]
    by_cases hj : j.val < d'
    · set j' : Fin d' := ⟨j.val, hj⟩
      have hjj : j = emb j' := Fin.ext rfl
      rw [hjj]
      simp only [hemb, use_push]
      have hreal : ((k (emb j') + ∑ i, ∑ ℓ ∈ (F.θ i).support, F.fl n i ℓ * ℓ.use j' : ℕ) : ℝ)
          ≤ n := by
        push_cast
        have hcap := F.capacity j'
        have h1 : ∑ i, ∑ ℓ ∈ (F.θ i).support, (F.fl n i ℓ : ℝ) * (ℓ.use j' : ℝ) ≤
            n * ∑ i, (F.θ i).sum (fun ℓ c => c * (ℓ.use j' : ℝ)) := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [Finsupp.sum, mul_sum]
          refine sum_le_sum fun ℓ _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hfl_le i ℓ) (Nat.cast_nonneg _)
        have h2 : (n : ℝ) * ∑ i, (F.θ i).sum (fun ℓ c => c * (ℓ.use j' : ℝ)) ≤
            n * (1 - (k (emb j') : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg n)
        have h3 : (n : ℝ) * (1 - (k (emb j') : ℝ) / n) = n - k (emb j') := by
          rw [mul_sub, mul_one, hnx]
        linarith
      exact_mod_cast hreal
    · have h0 : ∀ i, ∀ ℓ ∈ (F.θ i).support, F.fl n i ℓ * (pushList hd ℓ).use j = 0 :=
        fun i ℓ _ => by rw [use_push_of_ge hd ℓ j (by omega), mul_zero]
      rw [sum_eq_zero fun i _ => sum_eq_zero (h0 i), add_zero]
      exact hk j
  · -- discrepancy
    set η' := max η 0 with hη'
    have hη'0 : 0 ≤ η' := le_max_right _ _
    have hηη' : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η' :=
      fun i => (hη i).trans (le_max_left _ _)
    have hs := sum_Idx (n := n) F k
      (fun i ℓ => |w (emb i) - (pushList hd ℓ).value w|) (fun j => |w j - SignedList.value w []|)
    rw [show (∑ z : F.Idx n k, |w (primary z) - (list z).value w|) = ∑ z : F.Idx n k,
        Sum.elim (fun a => (fun i ℓ => |w (emb i) - (pushList hd ℓ).value w|) a.1 a.2.1.1)
          (fun b => (fun j => |w j - SignedList.value w []|) b.1) z from
        sum_congr rfl fun z _ => by cases z <;> rfl, hs]
    simp only [nsmul_eq_mul]
    -- part 1: the floored lists
    have hpart1 : ∑ i, ∑ ℓ ∈ (F.θ i).support,
        (F.fl n i ℓ : ℝ) * |w (emb i) - (pushList hd ℓ).value w| ≤ n * W * E + η' * d' * n := by
      have hstep : ∀ i, ∀ ℓ ∈ (F.θ i).support,
          (F.fl n i ℓ : ℝ) * |w (emb i) - (pushList hd ℓ).value w| ≤
            η' * ((F.fl n i ℓ : ℝ) + F.fl n i ℓ * ℓ.mass) +
              W * (n * (F.θ i ℓ * |t i - ℓ.value t|)) := by
        intro i ℓ _
        have h1 := step_discrepancy hd t w W η' hW hηη' i ℓ
        have hfl0 : (0 : ℝ) ≤ F.fl n i ℓ := Nat.cast_nonneg _
        have h2 : (F.fl n i ℓ : ℝ) * |t i - ℓ.value t| ≤ n * (F.θ i ℓ * |t i - ℓ.value t|) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hfl_le i ℓ) (abs_nonneg _)
        calc (F.fl n i ℓ : ℝ) * |w (emb i) - (pushList hd ℓ).value w|
            ≤ F.fl n i ℓ * (η' + W * |t i - ℓ.value t| + η' * ℓ.mass) :=
              mul_le_mul_of_nonneg_left h1 hfl0
          _ = η' * ((F.fl n i ℓ : ℝ) + F.fl n i ℓ * ℓ.mass) +
                W * ((F.fl n i ℓ : ℝ) * |t i - ℓ.value t|) := by ring
          _ ≤ _ := by gcongr
      -- error part
      have herr : ∑ i, ∑ ℓ ∈ (F.θ i).support, (n : ℝ) * (F.θ i ℓ * |t i - ℓ.value t|) ≤ n * E := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left F.error (Nat.cast_nonneg n)
      -- slot part
      have hslots : ∑ i, ∑ ℓ ∈ (F.θ i).support, ((F.fl n i ℓ : ℝ) + F.fl n i ℓ * ℓ.mass) ≤
          d' * n := by
        simp only [sum_add_distrib]
        have hA : ∑ i, ∑ ℓ ∈ (F.θ i).support, (F.fl n i ℓ : ℝ) ≤ ∑ i, (k (emb i) : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have := hused_le i
          have : ((F.used n i : ℕ) : ℝ) ≤ k (emb i) := by exact_mod_cast this
          simpa [FracAllocation.used] using this
        have hB : ∑ i, ∑ ℓ ∈ (F.θ i).support, (F.fl n i ℓ : ℝ) * ℓ.mass ≤
            ∑ j, ((n : ℝ) - k (emb j)) := by
          have : ∀ i, ∀ ℓ ∈ (F.θ i).support, (F.fl n i ℓ : ℝ) * ℓ.mass =
              ∑ j, (F.fl n i ℓ : ℝ) * ℓ.use j := fun i ℓ _ => by
            rw [← mul_sum, ← sum_use]; push_cast; rfl
          rw [sum_congr rfl fun i _ => sum_congr rfl (this i)]
          simp only [sum_comm (s := (F.θ _).support)]
          rw [sum_comm]
          refine sum_le_sum fun j _ => ?_
          have hcap := F.capacity j
          calc ∑ i, ∑ ℓ ∈ (F.θ i).support, (F.fl n i ℓ : ℝ) * ℓ.use j
              ≤ ∑ i, ∑ ℓ ∈ (F.θ i).support, (n : ℝ) * (F.θ i ℓ * ℓ.use j) := by
                refine sum_le_sum fun i _ => sum_le_sum fun ℓ _ => ?_
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hfl_le i ℓ) (Nat.cast_nonneg _)
            _ = n * ∑ i, (F.θ i).sum (fun ℓ c => c * (ℓ.use j : ℝ)) := by
                simp only [Finsupp.sum, mul_sum]
            _ ≤ n * (1 - (k (emb j) : ℝ) / n) :=
                mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg n)
            _ = n - k (emb j) := by rw [mul_sub, mul_one, hnx]
        have : ∑ i : Fin d', (k (emb i) : ℝ) + ∑ j : Fin d', ((n : ℝ) - k (emb j)) = d' * n := by
          rw [← sum_add_distrib]; simp
        linarith
      calc _ ≤ ∑ i, ∑ ℓ ∈ (F.θ i).support, (η' * ((F.fl n i ℓ : ℝ) + F.fl n i ℓ * ℓ.mass) +
              W * (n * (F.θ i ℓ * |t i - ℓ.value t|))) :=
            sum_le_sum fun i _ => sum_le_sum (hstep i)
        _ = η' * ∑ i, ∑ ℓ ∈ (F.θ i).support, ((F.fl n i ℓ : ℝ) + F.fl n i ℓ * ℓ.mass) +
              W * ∑ i, ∑ ℓ ∈ (F.θ i).support, (n : ℝ) * (F.θ i ℓ * |t i - ℓ.value t|) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum, ← sum_add_distrib]
        _ ≤ η' * (d' * n) + W * (n * E) :=
            add_le_add (mul_le_mul_of_nonneg_left hslots hη'0) (mul_le_mul_of_nonneg_left herr hW)
        _ = n * W * E + η' * d' * n := by ring
    -- part 2: bare steps
    have hpart2 : ∑ j, ((k j - F.usedAll n j : ℕ) : ℝ) * |w j - SignedList.value w []| ≤
        d' * (4 * d' + 1) ^ maxLen + n * (d - d') := by
      have hb : ∀ j : Fin d, ((k j - F.usedAll n j : ℕ) : ℝ) * |w j - SignedList.value w []| ≤
          ((if j.val < d' then (4 * d' + 1) ^ maxLen else n : ℕ) : ℝ) := by
        intro j
        have hv : SignedList.value w [] = 0 := by simp [SignedList.value]
        rw [hv, sub_zero]
        have hbare : k j - F.usedAll n j ≤ if j.val < d' then (4 * d' + 1) ^ maxLen else n := by
          unfold FracAllocation.usedAll
          split_ifs with h
          · have key : ∀ j' : Fin d', k (emb j') - F.used n j' ≤ (4 * d' + 1) ^ maxLen :=
              fun j' => by have := hk_le j'; have := hsupp j'; omega
            have hjj : emb ⟨j.val, h⟩ = j := Fin.ext rfl
            calc k j - F.used n ⟨j.val, h⟩ = k (emb ⟨j.val, h⟩) - F.used n ⟨j.val, h⟩ := by
                  rw [hjj]
              _ ≤ _ := key _
          · have := hk j; omega
        calc ((k j - F.usedAll n j : ℕ) : ℝ) * |w j| ≤ ((k j - F.usedAll n j : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (hw1 j) (Nat.cast_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact_mod_cast hbare
      refine (sum_le_sum fun j _ => hb j).trans ?_
      have hnat : ∑ j : Fin d, (if j.val < d' then (4 * d' + 1) ^ maxLen else n) =
          d' * (4 * d' + 1) ^ maxLen + (d - d') * n := by
        rw [Fin.sum_univ_eq_sum_range (fun m => if m < d' then (4 * d' + 1) ^ maxLen else n) d,
          ← sum_range_add_sum_Ico _ hd,
          sum_congr rfl (g := fun _ => (4 * d' + 1) ^ maxLen)
            (fun m hm => ite_eq_left (mem_range.mp hm)),
          sum_congr rfl (g := fun _ => n)
            (fun m hm => ite_eq_right (by have := (mem_Ico.mp hm).1; omega))]
        simp [mul_comm]
      have hcast : ∑ j : Fin d, (((if j.val < d' then (4 * d' + 1) ^ maxLen else n : ℕ)) : ℝ) =
          ((d' * (4 * d' + 1) ^ maxLen + (d - d') * n : ℕ) : ℝ) := by
        rw [← hnat, Nat.cast_sum]
      rw [hcast]
      push_cast [Nat.cast_sub hd]
      ring_nf
      exact le_refl _
    have hfin : η' * d' * n = η * d' * n := by
      rcases Nat.eq_zero_or_pos d' with h0 | hpos
      · simp [h0]
      · have : 0 ≤ η := (abs_nonneg _).trans (hη ⟨0, hpos⟩)
        rw [hη', max_eq_left this]
    linarith

end Selector
