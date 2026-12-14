import Submission.Selector.PriceFunction

/-!
# Finite menus suffice at grid points

entropy.md ("Dual problem and lattice"): "A sum with `|y| > 4` is dominated by the empty list.
Remove zero-sum sublists and reorder the rest, always opposing the current partial sum if
possible. Each step has magnitude less than 3 and the final one-sign tail ends at `y`. The
partial sums, including zero, are distinct points of `N⁻¹ℤ` in `[-4,4]`. Thus lists of length
at most `8N` suffice for all nonnegative prices."

* `length_le_of_noZeroSubsum`: the integer core. A list of integers (given as `v : α → ℤ`)
  with `|v| ≤ B`, total `|σ| ≤ C`, `0 ≤ B ≤ C`, and no nonempty zero-sum sub-multiset has length
  at most `2C`. The proof orders it greedily (`greedy_order`) so that the partial sums stay in
  `[-C, C]`; they are pairwise distinct, since equal partial sums bound a zero-sum segment.
* `exists_short_dominating`: for site weights in `N⁻¹ℤ` with `|t_j| ≤ 3/2` and a target
  `|y| ≤ 2`, every list allowed at layer `r` is dominated (`listCost` is not larger) by a list
  allowed at layer `r` of length `≤ 8N`.
* `exists_menu_min`: the layer price at such a target is attained by a short allowed list.
* `exists_prices_layerPrice`: separation (`PriceDual`) restated with the unrestricted layer
  prices `q_{r(i)}(t_i)` (entropy.md eq. (1)).
-/

namespace Selector

open Finset

section Greedy

variable {α : Type*} [DecidableEq α] (v : α → ℤ) (B C : ℤ)

/-- Invariant of the greedy ordering: the partial sum is small, or every remaining step has
the sign of the partial sum. -/
def GreedyInv (S : ℤ) (M : List α) : Prop :=
  |S| ≤ B ∨ (0 ≤ S ∧ ∀ x ∈ M, 0 ≤ v x) ∨ (S ≤ 0 ∧ ∀ x ∈ M, v x ≤ 0)

omit [DecidableEq α] in
theorem sum_map_nonpos : ∀ {M : List α}, (∀ x ∈ M, v x ≤ 0) → (M.map v).sum ≤ 0
  | [], _ => by simp
  | a :: M, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_nonpos (M := M) (fun x hx => h x (List.mem_cons_of_mem a hx))
    have := h a List.mem_cons_self
    linarith

/-- **Greedy ordering** ("always opposing the current partial sum if possible"). -/
theorem greedy_order (hBC : B ≤ C) :
    ∀ (n : ℕ) (M : List α) (S : ℤ), M.length = n → (∀ x ∈ M, |v x| ≤ B) → |S| ≤ C →
      |S + (M.map v).sum| ≤ C → GreedyInv v B S M →
      ∃ L : List α, L.Perm M ∧ ∀ k ≤ L.length, |S + ((L.take k).map v).sum| ≤ C := by
  intro n
  induction n with
  | zero =>
    intro M S hM _ hS _ _
    rw [List.length_eq_zero_iff] at hM
    subst hM
    refine ⟨[], List.Perm.refl _, fun k hk => ?_⟩
    simp only [List.length_nil, nonpos_iff_eq_zero] at hk
    subst hk
    simpa using hS
  | succ n ih =>
    intro M S hM hB hS hSM hinv
    by_cases hopp : |S| ≤ B ∧ ∃ x ∈ M, (0 ≤ S ∧ v x < 0) ∨ (S < 0 ∧ 0 < v x)
    · obtain ⟨hSB, x, hx, hsg⟩ := hopp
      have hperm : M.Perm (x :: M.erase x) := List.perm_cons_erase hx
      have hsum : (M.map v).sum = v x + ((M.erase x).map v).sum := by
        rw [(hperm.map v).sum_eq]; simp
      have hxB := abs_le.mp (hB x hx)
      have hS' : |S + v x| ≤ B := by
        rw [abs_le]; have := abs_le.mp hSB
        rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hlen : (M.erase x).length = n := by
        rw [List.length_erase_of_mem hx, hM]; rfl
      obtain ⟨L', hL', hpart⟩ := ih (M.erase x) (S + v x) hlen
        (fun y hy => hB y (List.mem_of_mem_erase hy)) (hS'.trans hBC)
        (by rw [add_assoc, ← hsum]; exact hSM) (Or.inl hS')
      refine ⟨x :: L', (hL'.cons x).trans hperm.symm, fun k hk => ?_⟩
      cases k with
      | zero => simpa using hS
      | succ k =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [← add_assoc]
        exact hpart k (by simpa using hk)
    · -- every remaining step has the sign of `S`
      have hss : (0 ≤ S ∧ ∀ x ∈ M, 0 ≤ v x) ∨ (S ≤ 0 ∧ ∀ x ∈ M, v x ≤ 0) := by
        rcases hinv with h | h | h
        · by_cases h0 : 0 ≤ S
          · refine Or.inl ⟨h0, fun x hx => ?_⟩
            by_contra hneg; push Not at hneg
            exact hopp ⟨h, x, hx, Or.inl ⟨h0, hneg⟩⟩
          · push Not at h0
            refine Or.inr ⟨h0.le, fun x hx => ?_⟩
            by_contra hpos; push Not at hpos
            exact hopp ⟨h, x, hx, Or.inr ⟨h0, hpos⟩⟩
        · exact Or.inl h
        · exact Or.inr h
      cases M with
      | nil => simp at hM
      | cons x M' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hM
        simp only [List.map_cons, List.sum_cons] at hSM
        have hB' : ∀ y ∈ M', |v y| ≤ B := fun y hy => hB y (List.mem_cons_of_mem x hy)
        rcases hss with ⟨h0, hall⟩ | ⟨h0, hall⟩
        · have hx0 := hall x List.mem_cons_self
          have hrest : 0 ≤ (M'.map v).sum :=
            List.sum_nonneg (by simpa using fun y hy => hall y (List.mem_cons_of_mem x hy))
          have hSC := abs_le.mp hSM
          obtain ⟨L', hL', hpart⟩ := ih M' (S + v x) hM hB'
            (by rw [abs_le]; constructor <;> linarith)
            (by rw [add_assoc]; exact hSM)
            (Or.inr (Or.inl ⟨by linarith, fun y hy => hall y (List.mem_cons_of_mem x hy)⟩))
          refine ⟨x :: L', hL'.cons x, fun k hk => ?_⟩
          cases k with
          | zero => simpa using hS
          | succ k =>
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            rw [← add_assoc]
            exact hpart k (by simpa using hk)
        · have hx0 := hall x List.mem_cons_self
          have hrest : (M'.map v).sum ≤ 0 :=
            sum_map_nonpos v fun y hy => hall y (List.mem_cons_of_mem x hy)
          have hSC := abs_le.mp hSM
          obtain ⟨L', hL', hpart⟩ := ih M' (S + v x) hM hB'
            (by rw [abs_le]; constructor <;> linarith)
            (by rw [add_assoc]; exact hSM)
            (Or.inr (Or.inr ⟨by linarith, fun y hy => hall y (List.mem_cons_of_mem x hy)⟩))
          refine ⟨x :: L', hL'.cons x, fun k hk => ?_⟩
          cases k with
          | zero => simpa using hS
          | succ k =>
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            rw [← add_assoc]
            exact hpart k (by simpa using hk)

/-- **Short zero-sum-free lists.** A list with steps `|v| ≤ B`, total `|σ| ≤ C`, `0 ≤ B ≤ C`
and no nonempty zero-sum sub-multiset has length at most `2C`. -/
theorem length_le_of_noZeroSubsum (M : List α) (hB0 : 0 ≤ B) (hBC : B ≤ C)
    (hB : ∀ x ∈ M, |v x| ≤ B) (hsum : |(M.map v).sum| ≤ C)
    (hz : ∀ s : Multiset α, s ≤ (M : Multiset α) → s ≠ 0 → (s.map v).sum ≠ 0) :
    (M.length : ℤ) ≤ 2 * C := by
  have hC0 : 0 ≤ C := hB0.trans hBC
  obtain ⟨L, hL, hpart⟩ := greedy_order v B C hBC M.length M 0 rfl hB (by simpa using hC0)
    (by simpa using hsum) (Or.inl (by simpa using hB0))
  set P : ℕ → ℤ := fun k => ((L.take k).map v).sum with hP
  have hmaps : Set.MapsTo P ↑(Finset.range (L.length + 1)) ↑(Finset.Icc (-C) C) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    have := hpart k (by omega)
    simp only [zero_add] at this
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact abs_le.mp this
  have hseg : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ L.length → P k₁ ≠ P k₂ := by
    intro k₁ k₂ h12 h2 heq
    set seg := (L.drop k₁).take (k₂ - k₁) with hseg
    have htake : L.take k₂ = L.take k₁ ++ seg := by
      rw [hseg, ← List.take_add]; congr 1; omega
    have hsum0 : (seg.map v).sum = 0 := by
      have : P k₂ = P k₁ + (seg.map v).sum := by
        simp only [hP, htake, List.map_append, List.sum_append]
      linarith
    have hne : seg ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [hseg, List.length_take, List.length_drop, List.length_nil] at this
      omega
    have hsub : (seg : Multiset α) ≤ (M : Multiset α) := by
      rw [← Multiset.coe_eq_coe.mpr hL, Multiset.coe_le]
      exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm
    exact hz seg hsub (by simpa using hne) (by simpa using hsum0)
  have hinj : Set.InjOn P ↑(Finset.range (L.length + 1)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · exact absurd heq (hseg k₁ k₂ h (by omega))
    · exact h
    · exact absurd heq.symm (hseg k₂ k₁ h (by omega))
  have := Finset.card_le_card_of_injOn P hmaps hinj
  rw [Finset.card_range, Int.card_Icc] at this
  have hlen : L.length = M.length := hL.length_eq
  omega

/-- A sub-multiset with the same sum and no nonempty zero-sum sub-multiset ("remove zero-sum
sublists"). -/
theorem exists_le_noZeroSubsum :
    ∀ (n : ℕ) (m : Multiset α), Multiset.card m = n → ∃ m' ≤ m, (m'.map v).sum = (m.map v).sum ∧
      ∀ s ≤ m', s ≠ 0 → (s.map v).sum ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    by_cases h : ∃ s ≤ m, s ≠ 0 ∧ (s.map v).sum = 0
    · obtain ⟨s, hs, hs0, hsum⟩ := h
      have hcard : Multiset.card (m - s) < n := by
        rw [Multiset.card_sub hs, ← hm]
        have : 0 < Multiset.card s := Multiset.card_pos.mpr hs0
        have : Multiset.card s ≤ Multiset.card m := Multiset.card_le_card hs
        omega
      obtain ⟨m', hm', hsum', hz⟩ := ih _ hcard (m - s) rfl
      refine ⟨m', hm'.trans (Multiset.sub_le_self _ _), ?_, hz⟩
      rw [hsum']
      conv_rhs => rw [← Multiset.add_sub_cancel hs]
      rw [Multiset.map_add, Multiset.sum_add, hsum, add_zero]
    · push Not at h
      exact ⟨m, le_rfl, rfl, fun s hs hs0 => h s hs hs0⟩

end Greedy

end Selector

namespace Selector

open Finset

section Domination

variable {s : ℕ} (layer : Fin s → ℕ) (t c : Fin s → ℝ) {lam : ℝ}

/-- The integer step `± m z_j` of a term, for site weights `t_j = z_j / N`. -/
def termStep (z : Fin s → ℤ) (τ : Term s) : ℤ := τ.coeff * z τ.site

theorem value_mul_eq {N : ℕ} (hN : 0 < N) (z : Fin s → ℤ) (ht : ∀ j, t j = z j / N)
    (ℓ : SignedList s) : ℓ.value t * N = (((ℓ.map (termStep z)).sum : ℤ) : ℝ) := by
  induction ℓ with
  | nil => simp
  | cons τ ℓ ih =>
    rw [SignedList.value_cons, add_mul, ih, ht]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, termStep, Int.cast_mul]
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp

theorem use_eq_multiset (ℓ : SignedList s) (j : Fin s) :
    ℓ.use j = ((ℓ : Multiset (Term s)).map fun τ => if τ.site = j then τ.mult else 0).sum := by
  simp [SignedList.use]

/-- **Short lists dominate** (entropy.md: "lists of length at most `8N` suffice"). -/
theorem exists_short_dominating (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) {N : ℕ} (hN : 0 < N)
    (z : Fin s → ℤ) (ht : ∀ j, t j = z j / N) (htb : ∀ j, |t j| ≤ 3 / 2) {y : ℝ}
    (hy : |y| ≤ 2) {r : ℕ} {ℓ : SignedList s} (hℓ : LayerAllowed layer r ℓ) :
    ∃ ℓ', LayerAllowed layer r ℓ' ∧ ℓ'.length ≤ 8 * N ∧
      listCost t c lam y ℓ' ≤ listCost t c lam y ℓ := by
  classical
  set v := termStep z with hvdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : ∀ τ : Term s, |v τ| ≤ 3 * N := by
    intro τ
    have hz : |(z τ.site : ℝ)| ≤ 3 / 2 * N := by
      have := htb τ.site
      rw [ht, abs_div, Nat.abs_cast, div_le_iff₀ hNpos] at this
      exact this
    have hco : |(τ.coeff : ℝ)| ≤ 2 := by
      obtain ⟨j, b, n⟩ := τ
      cases b <;> cases n <;> norm_num [Term.coeff, Term.mult]
    have : |((v τ : ℤ) : ℝ)| ≤ 3 * N := by
      simp only [hvdef, termStep, Int.cast_mul, abs_mul]
      calc |(τ.coeff : ℝ)| * |(z τ.site : ℝ)| ≤ 2 * (3 / 2 * N) :=
            mul_le_mul hco hz (abs_nonneg _) (by norm_num)
        _ = 3 * N := by ring
    exact_mod_cast this
  have hcost0 : ∀ ℓ' : SignedList s, 0 ≤ ∑ j, c j * (ℓ'.use j : ℝ) := fun ℓ' =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by positivity)
  by_cases hbig : (4 * N : ℤ) < |(ℓ.map v).sum|
  · refine ⟨[], layerAllowed_nil layer r, by simp, ?_⟩
    rw [listCost_nil]
    have hval : 4 < |ℓ.value t| := by
      have e := value_mul_eq t hN z ht ℓ
      have : ((4 * N : ℤ) : ℝ) < |(((ℓ.map v).sum : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hbig
      rw [← e, abs_mul, Nat.abs_cast] at this
      push_cast at this
      nlinarith
    have : |y| ≤ |y - ℓ.value t| := by
      have := abs_sub_abs_le_abs_sub (ℓ.value t) y
      rw [abs_sub_comm] at this
      linarith
    unfold listCost
    have := hcost0 ℓ
    nlinarith
  · push Not at hbig
    obtain ⟨m', hm', hsum', hz'⟩ := exists_le_noZeroSubsum v _ (ℓ : Multiset (Term s)) rfl
    refine ⟨m'.toList, fun τ hτ => hℓ τ ?_, ?_, ?_⟩
    · rw [Multiset.mem_toList] at hτ
      exact Multiset.mem_coe.mp (Multiset.mem_of_le hm' hτ)
    · have hsumL : (m'.toList.map v).sum = (ℓ.map v).sum := by
        have : ((m'.toList : Multiset (Term s)).map v).sum = (m'.map v).sum := by
          rw [Multiset.coe_toList]
        rw [Multiset.map_coe, Multiset.sum_coe] at this
        rw [this, hsum']; simp
      have := length_le_of_noZeroSubsum v (3 * N) (4 * N) m'.toList (by positivity)
        (by omega) (fun τ _ => hv τ) (by rw [hsumL]; exact hbig)
        (fun s hs hs0 => hz' s (by rwa [Multiset.coe_toList] at hs) hs0)
      omega
    · have hvalue : SignedList.value t m'.toList = ℓ.value t := by
        have e1 := value_mul_eq t hN z ht m'.toList
        have e2 := value_mul_eq t hN z ht ℓ
        have : (m'.toList.map v).sum = (ℓ.map v).sum := by
          have : ((m'.toList : Multiset (Term s)).map v).sum = (m'.map v).sum := by
            rw [Multiset.coe_toList]
          rw [Multiset.map_coe, Multiset.sum_coe] at this
          rw [this, hsum']; simp
        have h3 : SignedList.value t m'.toList * N = ℓ.value t * N := by
          rw [e1, e2, this]
        exact mul_right_cancel₀ hNpos.ne' h3
      have huse : ∀ j, SignedList.use m'.toList j ≤ ℓ.use j := by
        intro j
        rw [use_eq_multiset, use_eq_multiset, Multiset.coe_toList]
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hm'
        rw [hu, Multiset.map_add, Multiset.sum_add]
        exact Nat.le_add_right _ _
      unfold listCost
      rw [hvalue]
      have : ∑ j, c j * (SignedList.use m'.toList j : ℝ) ≤ ∑ j, c j * (ℓ.use j : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast huse j) (hc j)
      linarith

/-- The layer price at a target `|y| ≤ 2` is attained by an allowed list of length `≤ 8N`. -/
theorem exists_menu_min (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) {N : ℕ} (hN : 0 < N)
    (z : Fin s → ℤ) (ht : ∀ j, t j = z j / N) (htb : ∀ j, |t j| ≤ 3 / 2) {y : ℝ}
    (hy : |y| ≤ 2) (r : ℕ) :
    ∃ ℓ, LayerAllowed layer r ℓ ∧ ℓ.length ≤ 8 * N ∧
      listCost t c lam y ℓ ≤ layerPrice layer t c lam r y := by
  classical
  set F := (menuLists s (8 * N)).filter (LayerAllowed layer r)
  have hnil : ([] : SignedList s) ∈ F :=
    Finset.mem_filter.mpr ⟨mem_menuLists.mpr (by simp), layerAllowed_nil layer r⟩
  obtain ⟨ℓ, hℓF, hmin⟩ := F.exists_min_image (listCost t c lam y) ⟨_, hnil⟩
  obtain ⟨hℓs, hℓa⟩ := Finset.mem_filter.mp hℓF
  refine ⟨ℓ, hℓa, mem_menuLists.mp hℓs, le_layerPrice layer t fun ℓ₀ h₀ => ?_⟩
  obtain ⟨ℓ', h', hlen', hcost'⟩ := exists_short_dominating layer t c hc hlam hN z ht htb hy h₀
  exact (hmin ℓ' (Finset.mem_filter.mpr ⟨mem_menuLists.mpr hlen', h'⟩)).trans hcost'

end Domination

/-- **Separation with layer prices** (entropy.md, eq. (1)): if the allocation with lists of
length `≤ 8N` fails, and the site weights lie in `N⁻¹ℤ` with `|t_j| ≤ 3/2`, there are prices
`c ≥ 0`, `λ ≥ 0` with
`∑_j (1 - x_j) c_j + λ E < ∑_i x_i q_{r(i)}(t_i)`, where `q` is the unrestricted `layerPrice`. -/
theorem exists_prices_layerPrice {d' N : ℕ} (layer : Fin d' → ℕ) (t x : Fin d' → ℝ)
    (budget : ℝ) (hN : 0 < N) (z : Fin d' → ℤ) (ht : ∀ j, t j = z j / N)
    (htb : ∀ j, |t j| ≤ 3 / 2) (hx : ∀ i, 0 ≤ x i)
    (h : ¬ AllocationHyp d' layer t x budget (8 * N)) :
    ∃ (c : Fin d' → ℝ) (lam : ℝ), (∀ j, 0 ≤ c j) ∧ 0 ≤ lam ∧
      ∑ j, (1 - x j) * c j + lam * budget <
        ∑ i, x i * layerPrice layer t c lam (layer i) (t i) := by
  obtain ⟨c, lam, m, hc, hlam, hlt, hsel⟩ :=
    exists_prices_of_not_allocationHyp layer t x budget (8 * N) hx h
  refine ⟨c, lam, hc, hlam, lt_of_lt_of_le hlt ?_⟩
  have hex : ∀ i, ∃ ℓ, LayerAllowed layer (layer i) ℓ ∧ ℓ.length ≤ 8 * N ∧
      listCost t c lam (t i) ℓ ≤ layerPrice layer t c lam (layer i) (t i) := fun i =>
    exists_menu_min layer t c hc hlam hN z ht htb ((htb i).trans (by norm_num)) (layer i)
  choose sel hsa hsl hsc using hex
  refine (hsel sel (fun i => (allowed_iff_layerAllowed layer i (sel i)).mpr (hsa i)) hsl).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsc i) (hx i)

end Selector
