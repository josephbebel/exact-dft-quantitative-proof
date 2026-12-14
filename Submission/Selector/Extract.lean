import Mathlib

set_option autoImplicit false

/-!
# Extreme-coefficient extraction modulo two

interpolation.md, "A certificate for each extreme coefficient". Over `ZMod 2` put
`Y(w) = ∏_i (1 + X_i)^{w_i}`, so that `(Y w).coeff k = ∏_i C(w_i, k_i)` is the binary row
`p_k(w)`. A cube of difference steps produces `Y(b) ∏_s (Y(v⁺_s) + Y(v⁻_s))`, whose
coefficients in degree `≤ M` are those of the product of the linear symbols.
-/

namespace Selector

open MvPolynomial Finset

variable {d : ℕ}

/-- `Y(w) = ∏_i (1 + X_i)^{w_i}` over `ZMod 2`. -/
noncomputable def Y (w : Fin d → ℕ) : MvPolynomial (Fin d) (ZMod 2) := ∏ i, (1 + X i) ^ (w i)

theorem Y_add (a b : Fin d → ℕ) : Y (a + b) = Y a * Y b := by
  simp [Y, pow_add, prod_mul_distrib]

theorem Y_zero : Y (0 : Fin d → ℕ) = 1 := by simp [Y]

theorem Y_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℕ) :
    Y (∑ x ∈ s, f x) = ∏ x ∈ s, Y (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Y_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Y_add, ih]

theorem one_add_X_pow (i : Fin d) (m : ℕ) :
    ((1 + X i) ^ m : MvPolynomial (Fin d) (ZMod 2)) =
      ∑ a ∈ range (m + 1), C ((m.choose a : ZMod 2)) * monomial (Finsupp.single i a) 1 := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun a _ => ?_
  rw [one_pow, mul_one, X_pow_eq_monomial, mul_comm]
  congr 1

theorem coeff_Y (w : Fin d → ℕ) (k : Fin d →₀ ℕ) :
    (Y w).coeff k = ∏ i, ((w i).choose (k i) : ZMod 2) := by
  classical
  unfold Y
  simp_rw [one_add_X_pow]
  rw [prod_univ_sum]
  have hterm : ∀ a : Fin d → ℕ,
      (∏ i, C ((w i).choose (a i) : ZMod 2) * monomial (Finsupp.single i (a i)) 1 :
        MvPolynomial (Fin d) (ZMod 2)) =
      C (∏ i, ((w i).choose (a i) : ZMod 2)) *
        monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
    intro a
    rw [prod_mul_distrib, ← map_prod, ← monomial_sum_one,
      Finsupp.equivFunOnFinite_symm_eq_sum]
  simp_rw [hterm, coeff_sum, coeff_C_mul, coeff_monomial]
  have hiff : ∀ a : Fin d → ℕ, (Finsupp.equivFunOnFinite.symm a = k) ↔ a = ⇑k := by
    intro a
    constructor
    · rintro rfl; rfl
    · rintro rfl; simp
  simp_rw [hiff, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · simp
  · simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at h
    obtain ⟨i, hi⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem coeff_zero_Y (w : Fin d → ℕ) : (Y w).coeff 0 = 1 := by
  rw [coeff_Y]; simp

theorem coeff_single_Y (w : Fin d → ℕ) (i : Fin d) :
    (Y w).coeff (Finsupp.single i 1) = (w i : ZMod 2) := by
  classical
  rw [coeff_Y, ← mul_prod_erase _ _ (mem_univ i)]
  rw [prod_eq_one]
  · simp
  · intro j hj
    rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
    simp

/-! ### Lower bounds on the support weight -/

/-- All monomials of `P` have `wt ≥ m`. -/
def WLow (wt : (Fin d →₀ ℕ) →+ ℕ) (m : ℕ) (P : MvPolynomial (Fin d) (ZMod 2)) : Prop :=
  ∀ k ∈ P.support, m ≤ wt k

namespace WLow

variable {wt : (Fin d →₀ ℕ) →+ ℕ}

theorem of_coeff {m : ℕ} {P : MvPolynomial (Fin d) (ZMod 2)}
    (h : ∀ k, wt k < m → P.coeff k = 0) : WLow wt m P := by
  intro k hk
  by_contra hlt
  exact (mem_support_iff.mp hk) (h k (by omega))

theorem coeff_eq_zero {m : ℕ} {P : MvPolynomial (Fin d) (ZMod 2)} (h : WLow wt m P)
    {k : Fin d →₀ ℕ} (hk : wt k < m) : P.coeff k = 0 := by
  by_contra hne
  have := h k (mem_support_iff.mpr hne)
  omega

theorem mono {m m' : ℕ} {P : MvPolynomial (Fin d) (ZMod 2)} (h : WLow wt m P) (hm : m' ≤ m) :
    WLow wt m' P := fun k hk => hm.trans (h k hk)

theorem add {m : ℕ} {P Q : MvPolynomial (Fin d) (ZMod 2)} (hP : WLow wt m P)
    (hQ : WLow wt m Q) : WLow wt m (P + Q) :=
  of_coeff fun k hk => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP.coeff_eq_zero hk, hQ.coeff_eq_zero hk, add_zero]

theorem sub {m : ℕ} {P Q : MvPolynomial (Fin d) (ZMod 2)} (hP : WLow wt m P)
    (hQ : WLow wt m Q) : WLow wt m (P - Q) :=
  of_coeff fun k hk => by rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hP.coeff_eq_zero hk, hQ.coeff_eq_zero hk, sub_zero]

theorem mul {a b : ℕ} {P Q : MvPolynomial (Fin d) (ZMod 2)} (hP : WLow wt a P)
    (hQ : WLow wt b Q) : WLow wt (a + b) (P * Q) := by
  classical
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hk)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

theorem prod {ι : Type*} (s : Finset ι) (m : ι → ℕ) (P : ι → MvPolynomial (Fin d) (ZMod 2))
    (h : ∀ i ∈ s, WLow wt (m i) (P i)) : WLow wt (∑ i ∈ s, m i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k _; simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem zero_left (P : MvPolynomial (Fin d) (ZMod 2)) : WLow wt 0 P := fun _ _ => Nat.zero_le _

end WLow

theorem cf_add (P Q : MvPolynomial (Fin d) (ZMod 2)) (k : Fin d →₀ ℕ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem cf_sub (P Q : MvPolynomial (Fin d) (ZMod 2)) (k : Fin d →₀ ℕ) :
    (P - Q).coeff k = P.coeff k - Q.coeff k := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

/-- A product of perturbed factors: if `ℓ_i` has weight `≥ a_i` and `ε_i` has `≥ a_i + 1`, then
`∏ (ℓ_i + ε_i) - ∏ ℓ_i` has weight `≥ ∑ a_i + 1`. -/
theorem WLow.prod_perturb {ι : Type*} {wt : (Fin d →₀ ℕ) →+ ℕ} (s : Finset ι)
    (ℓ ε : ι → MvPolynomial (Fin d) (ZMod 2)) (a : ι → ℕ) (hℓ : ∀ i ∈ s, WLow wt (a i) (ℓ i))
    (hε : ∀ i ∈ s, WLow wt (a i + 1) (ε i)) :
    WLow wt (∑ i ∈ s, a i + 1) (∏ i ∈ s, (ℓ i + ε i) - ∏ i ∈ s, ℓ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self]; intro k hk; simp at hk
  | insert b s hb ih =>
    have hℓs : WLow wt (∑ i ∈ s, a i) (∏ i ∈ s, ℓ i) :=
      WLow.prod s a ℓ fun i hi => hℓ i (mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hℓ i (mem_insert_of_mem hi))
      (fun i hi => hε i (mem_insert_of_mem hi))
    rw [prod_insert hb, prod_insert hb, sum_insert hb]
    set A := ∏ i ∈ s, ℓ i
    set E := ∏ i ∈ s, (ℓ i + ε i) - A
    have hE : ∏ i ∈ s, (ℓ i + ε i) = A + E := by simp [E]
    rw [hE]
    have key : (ℓ b + ε b) * (A + E) - ℓ b * A = ℓ b * E + ε b * A + ε b * E := by ring
    rw [key]
    have h1 := (hℓ b (mem_insert_self b s)).mul ih'
    have h2 := (hε b (mem_insert_self b s)).mul hℓs
    have h3 := (hε b (mem_insert_self b s)).mul ih'
    exact ((h1.mono (by omega)).add (h2.mono (by omega))).add (h3.mono (by omega))

/-! ### Degree bookkeeping -/

theorem eq_zero_or_single_of_degree_lt_two (k : Fin d →₀ ℕ) (h : Finsupp.degree k < 2) :
    k = 0 ∨ ∃ i, k = Finsupp.single i 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at h
  by_cases h0 : ∀ i, k i = 0
  · left; ext i; simp [h0 i]
  · right
    push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hsplit := add_sum_erase univ (fun j => k j) (mem_univ i)
    have hrest : ∑ j ∈ univ.erase i, k j = 0 := by omega
    have hki : k i = 1 := by omega
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp [hki]
    · rw [Finsupp.single_eq_of_ne hj]
      exact (sum_eq_zero_iff.mp hrest) j (mem_erase.mpr ⟨hj, mem_univ j⟩)

/-! ### Linear symbols and the cube polynomial -/

/-- The linear symbol `∑_i (v⁺_i + v⁻_i mod 2) X_i` of a step `v = v⁺ - v⁻`. -/
noncomputable def linSym (vp vm : Fin d → ℕ) : MvPolynomial (Fin d) (ZMod 2) :=
  ∑ i, C ((vp i + vm i : ℕ) : ZMod 2) * X i

theorem coeff_linSym (vp vm : Fin d → ℕ) (k : Fin d →₀ ℕ) :
    (linSym vp vm).coeff k =
      ∑ i, if Finsupp.single i 1 = k then ((vp i + vm i : ℕ) : ZMod 2) else 0 := by
  classical
  simp only [linSym, coeff_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]

theorem coeff_linSym_single (vp vm : Fin d → ℕ) (j : Fin d) :
    (linSym vp vm).coeff (Finsupp.single j 1) = ((vp j + vm j : ℕ) : ZMod 2) := by
  classical
  rw [coeff_linSym]
  simp_rw [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  simp

theorem coeff_linSym_of_not_single (vp vm : Fin d → ℕ) (k : Fin d →₀ ℕ)
    (hk : ∀ j, k ≠ Finsupp.single j 1) : (linSym vp vm).coeff k = 0 := by
  rw [coeff_linSym]
  exact sum_eq_zero fun i _ => by simp [Ne.symm (hk i)]

theorem linSym_isHomogeneous (vp vm : Fin d → ℕ) : (linSym vp vm).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _

theorem linSym_low (vp vm : Fin d → ℕ) : WLow Finsupp.degree 1 (linSym vp vm) :=
  WLow.of_coeff fun k hk =>
    (linSym_isHomogeneous vp vm).coeff_eq_zero (by simp at hk ⊢; omega)

theorem step_low (vp vm : Fin d → ℕ) :
    WLow Finsupp.degree 2 (Y vp + Y vm - linSym vp vm) := by
  refine WLow.of_coeff fun k hk => ?_
  rw [cf_sub, cf_add]
  rcases eq_zero_or_single_of_degree_lt_two k hk with rfl | ⟨i, rfl⟩
  · rw [coeff_zero_Y, coeff_zero_Y, coeff_linSym_of_not_single]
    · decide
    · intro j h; exact (Finsupp.single_ne_zero.mpr one_ne_zero) h.symm
  · rw [coeff_single_Y, coeff_single_Y, coeff_linSym_single]
    push_cast; ring

theorem Y_sub_one_low (b : Fin d → ℕ) : WLow Finsupp.degree 1 (Y b - 1) := by
  refine WLow.of_coeff fun k hk => ?_
  have : k = 0 := by
    rcases eq_zero_or_single_of_degree_lt_two k (by omega) with h | ⟨i, rfl⟩
    · exact h
    · simp at hk
  subst this
  rw [cf_sub, coeff_zero_Y, AddMonoidAlgebra.coeff_one_zero, sub_self]

theorem cube_expand {M : ℕ} (b : Fin d → ℕ) (vp vm : Fin M → Fin d → ℕ) :
    ∑ T ∈ (univ : Finset (Fin M)).powerset, Y (b + ∑ s ∈ T, vp s + ∑ s ∈ univ \ T, vm s) =
      Y b * ∏ s, (Y (vp s) + Y (vm s)) := by
  classical
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [Y_add, Y_add, Y_sum, Y_sum, mul_assoc]

theorem cube_low {M : ℕ} (b : Fin d → ℕ) (vp vm : Fin M → Fin d → ℕ) :
    WLow Finsupp.degree (M + 1)
      (Y b * ∏ s, (Y (vp s) + Y (vm s)) - ∏ s, linSym (vp s) (vm s)) := by
  set ℓ := fun s => linSym (vp s) (vm s)
  set ε := fun s => Y (vp s) + Y (vm s) - linSym (vp s) (vm s)
  have hD : ∏ s, (Y (vp s) + Y (vm s)) = ∏ s, (ℓ s + ε s) := by
    refine prod_congr rfl fun s _ => ?_; simp [ℓ, ε]
  have hpert := WLow.prod_perturb (wt := Finsupp.degree) univ ℓ ε (fun _ => 1)
    (fun s _ => linSym_low _ _) (fun s _ => step_low _ _)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hpert
  have hL : WLow Finsupp.degree M (∏ s, ℓ s) := by
    have := WLow.prod (wt := Finsupp.degree) univ (fun _ => 1) ℓ (fun s _ => linSym_low _ _)
    simpa using this
  have hDlow : WLow Finsupp.degree M (∏ s, (ℓ s + ε s)) := by
    have : ∏ s, (ℓ s + ε s) = ∏ s, ℓ s + (∏ s, (ℓ s + ε s) - ∏ s, ℓ s) := by ring
    rw [this]; exact hL.add (hpert.mono (by omega))
  rw [hD]
  have : Y b * ∏ s, (ℓ s + ε s) - ∏ s, ℓ s =
      (Y b - 1) * ∏ s, (ℓ s + ε s) + (∏ s, (ℓ s + ε s) - ∏ s, ℓ s) := by ring
  rw [this]
  exact (((Y_sub_one_low b).mul hDlow).mono (by omega)).add hpert

/-! ### The product of the symbols isolates the extreme monomial -/

theorem weight_X_low (r : Fin d → ℕ) (i : Fin d) :
    WLow (Finsupp.weight r) (r i) (X i : MvPolynomial (Fin d) (ZMod 2)) := by
  classical
  intro k hk
  rw [support_X] at hk
  rw [Finset.mem_singleton.mp hk]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem prod_X_eq_monomial {M : ℕ} (p : Fin M → Fin d) :
    (∏ s, X (p s) : MvPolynomial (Fin d) (ZMod 2)) =
      monomial (∑ s, Finsupp.single (p s) 1) 1 := by
  rw [monomial_sum_one]
  rfl

theorem symbols_isolate {M : ℕ} (r : Fin d → ℕ) (p : Fin M → Fin d)
    (ℓ : Fin M → MvPolynomial (Fin d) (ZMod 2))
    (hℓ : ∀ s, WLow (Finsupp.weight r) (r (p s) + 1) (ℓ s - X (p s))) :
    WLow (Finsupp.weight r) (Finsupp.weight r (∑ s, Finsupp.single (p s) 1) + 1)
      (∏ s, ℓ s - monomial (∑ s, Finsupp.single (p s) 1) 1) := by
  have hpert := WLow.prod_perturb (wt := Finsupp.weight r) univ (fun s => X (p s))
    (fun s => ℓ s - X (p s)) (fun s => r (p s)) (fun s _ => weight_X_low r (p s))
    (fun s _ => hℓ s)
  simp only [add_sub_cancel] at hpert
  rw [← prod_X_eq_monomial]
  have hw : Finsupp.weight r (∑ s, Finsupp.single (p s) 1) = ∑ s, r (p s) := by
    rw [map_sum]
    refine sum_congr rfl fun s _ => ?_
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [hw]
  exact hpert

/-! ### The binary independence theorem -/

/-- **Cube hypothesis** for the order vector `k` (column set `B`, site ranks `r`): there are
`M` integer steps `v_s = v⁺_s - v⁻_s` (given by their nonnegative parts) with primary sites
`p s`, exactly `k_i` of them at site `i`, such that `v_s` is odd at its primary site and even at
every other site of rank `≤ r (p s)`, and a base point `b` such that every corner
`b + ∑_{s ∈ T} v⁺_s + ∑_{s ∉ T} v⁻_s` (i.e. `(b + ∑_s v⁻_s) + ∑_{s ∈ T} v_s`) lies in `B`. -/
def CubeHyp (B : Set (Fin d → ℕ)) (r : Fin d → ℕ) (k : Fin d →₀ ℕ) : Prop :=
  ∃ (M : ℕ) (p : Fin M → Fin d) (b : Fin d → ℕ) (vp vm : Fin M → Fin d → ℕ),
    (∀ i, (univ.filter fun s => p s = i).card = k i) ∧
    (∀ s, Odd (vp s (p s) + vm s (p s))) ∧
    (∀ s j, j ≠ p s → r j ≤ r (p s) → Even (vp s j + vm s j)) ∧
    (∀ T : Finset (Fin M), b + ∑ s ∈ T, vp s + ∑ s ∈ univ \ T, vm s ∈ B)

theorem symbol_low (r : Fin d → ℕ) (i : Fin d) (vp vm : Fin d → ℕ) (hodd : Odd (vp i + vm i))
    (heven : ∀ j, j ≠ i → r j ≤ r i → Even (vp j + vm j)) :
    WLow (Finsupp.weight r) (r i + 1) (linSym vp vm - X i) := by
  classical
  refine WLow.of_coeff fun k hk => ?_
  rw [cf_sub, coeff_X]
  by_cases hs : ∃ j, k = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := hs
    have hw : Finsupp.weight r (Finsupp.single j 1) = r j := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw] at hk
    rw [coeff_linSym_single]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), (ZMod.natCast_eq_one_iff_odd).mpr hodd, sub_self]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hji ((Finsupp.single_left_inj one_ne_zero).mp h).symm)),
        (ZMod.natCast_eq_zero_iff_even).mpr (heven j hji (by omega)), sub_zero]
  · push Not at hs
    rw [coeff_linSym_of_not_single _ _ _ hs, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs i h.symm)), sub_zero]

/-- **Binary independence** (interpolation.md, "A certificate for each extreme coefficient").
If every order vector of `I` has a difference cube inside the column set `B`, then the binary
rows `u ↦ ∏_i C(u_i, k_i) = coeff k (Y u)`, `k ∈ I`, are linearly independent over `ZMod 2`
on `B`. -/
theorem modTwo_independent (B : Set (Fin d → ℕ)) (r : Fin d → ℕ) (I : Finset (Fin d →₀ ℕ))
    (hcube : ∀ k ∈ I, CubeHyp B r k) (a : (Fin d →₀ ℕ) → ZMod 2)
    (hrel : ∀ u ∈ B, ∑ k ∈ I, a k * (Y u).coeff k = 0) : ∀ k ∈ I, a k = 0 := by
  classical
  by_contra hne
  push Not at hne
  set S := I.filter fun k => a k ≠ 0 with hSdef
  have hS : S.Nonempty := by
    obtain ⟨k, hk, hak⟩ := hne; exact ⟨k, mem_filter.mpr ⟨hk, hak⟩⟩
  obtain ⟨k1, hk1S, hk1max⟩ := S.exists_max_image Finsupp.degree hS
  set S' := S.filter fun k => Finsupp.degree k = Finsupp.degree k1 with hS'def
  have hS' : S'.Nonempty := ⟨k1, mem_filter.mpr ⟨hk1S, rfl⟩⟩
  obtain ⟨ks, hksS', hksmax⟩ := S'.exists_max_image (Finsupp.weight r) hS'
  obtain ⟨hksS, hksdeg⟩ := mem_filter.mp hksS'
  obtain ⟨hksI, haks⟩ := mem_filter.mp hksS
  obtain ⟨M, p, b, vp, vm, hcount, hodd, heven, hB⟩ := hcube ks hksI
  set κ : Fin d →₀ ℕ := ∑ s, Finsupp.single (p s) 1 with hκ
  have hκks : κ = ks := by
    ext i
    rw [hκ, Finsupp.finsetSum_apply, ← hcount i, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [Finsupp.single_apply]
  have hdegκ : Finsupp.degree κ = M := by
    rw [hκ, map_sum]; simp
  set F := ∑ T ∈ (univ : Finset (Fin M)).powerset,
    Y (b + ∑ s ∈ T, vp s + ∑ s ∈ univ \ T, vm s) with hF
  set Lp := ∏ s, linSym (vp s) (vm s) with hLp
  have hzero : ∑ k ∈ I, a k * F.coeff k = 0 := by
    simp_rw [hF, coeff_sum, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun T _ => hrel _ (hB T)
  have hlow : WLow Finsupp.degree (M + 1) (F - Lp) := by
    rw [hF, cube_expand]; exact cube_low b vp vm
  have hhom : Lp.IsHomogeneous M := by
    have := IsHomogeneous.prod univ (fun s => linSym (vp s) (vm s)) (fun _ => 1)
      (fun s _ => linSym_isHomogeneous _ _)
    simpa using this
  have hsym := symbols_isolate r p (fun s => linSym (vp s) (vm s))
    (fun s => symbol_low r (p s) (vp s) (vm s) (hodd s) (fun j hj hr => heven s j hj hr))
  rw [← hκ] at hsym
  have hFL : ∀ k, Finsupp.degree k ≤ M → F.coeff k = Lp.coeff k := by
    intro k hk
    have := hlow.coeff_eq_zero (k := k) (by omega)
    rw [cf_sub] at this
    exact sub_eq_zero.mp this
  have hLmon : ∀ k, Lp.coeff k = (Lp - monomial κ 1).coeff k + (monomial κ 1).coeff k := by
    intro k; rw [cf_sub]; ring
  have hmain : ∑ k ∈ I, a k * F.coeff k = a ks := by
    rw [sum_eq_single ks]
    · rw [hFL ks (by rw [← hκks, hdegκ]), hLmon, hsym.coeff_eq_zero (by rw [hκks]; omega),
        coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true hκks), zero_add, mul_one]
    · intro k hkI hkne
      by_cases hak : a k = 0
      · rw [hak, zero_mul]
      · have hkS : k ∈ S := mem_filter.mpr ⟨hkI, hak⟩
        have hdk : Finsupp.degree k ≤ M := by
          have := hk1max k hkS; rw [← hdegκ, hκks, hksdeg]; exact this
        rw [hFL k hdk]
        by_cases hdM : Finsupp.degree k = M
        · have hkS' : k ∈ S' := mem_filter.mpr ⟨hkS, by rw [hdM, ← hksdeg, ← hκks, hdegκ]⟩
          have hwk := hksmax k hkS'
          rw [hLmon, hsym.coeff_eq_zero (by rw [hκks]; omega), coeff_monomial,
            ite_eq_right_of_eq_false _ _ (eq_false (by rw [hκks]; exact Ne.symm hkne)), add_zero, mul_zero]
        · rw [hhom.coeff_eq_zero hdM, mul_zero]
    · intro h; exact absurd hksI h
  rw [hmain] at hzero
  exact haks hzero

end Selector
