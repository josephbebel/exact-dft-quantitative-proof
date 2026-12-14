import Mathlib

set_option autoImplicit false

/-! # The weighted charged mask of the multiscale label cover

Positions carry nonnegative integer weights `r p` (the binary alphabet sizes).
From every complementary pair of position sets choose the lighter member,
breaking ties by a fixed position `p₀`. The rational mask

  `P D = 2^(1-L) ∑_{U chosen} (-1)^|U ∩ D|`

equals `[D = ∅]` on every even set `D`. Expanding each character into
equality indicators gives rank-one equality rectangles on position sets `J`
whose weight is at most half of the total weight.

The multiscale construction is from the balanced-cover research note in
Joseph Bebel's Fourier repository (developed with OpenAI Codex). -/

namespace Multiscale.ChargedMask
open Finset

variable {L : ℕ}

/-- Total weight of a set of positions. -/
def omega (r : Fin L → ℕ) (U : Finset (Fin L)) : ℕ := ∑ p ∈ U, r p

/-- The lighter member of each complementary pair, ties broken by `p₀`. -/
def Chosen (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) : Prop :=
  2 * omega r U < omega r univ ∨ (2 * omega r U = omega r univ ∧ p₀ ∈ U)

instance (r : Fin L → ℕ) (p₀ : Fin L) : DecidablePred (Chosen r p₀) := fun _ => by
  unfold Chosen; infer_instance

def chosen (r : Fin L → ℕ) (p₀ : Fin L) : Finset (Finset (Fin L)) :=
  (univ : Finset (Finset (Fin L))).filter (Chosen r p₀)

/-- The character of `U` at the set `D` of differing positions. -/
def chi (U D : Finset (Fin L)) : ℚ := (-1) ^ (U ∩ D).card

/-- The weighted charged mask. -/
def P (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U ∈ chosen r p₀, chi U D

theorem omega_compl (r : Fin L → ℕ) (U : Finset (Fin L)) :
    omega r U + omega r Uᶜ = omega r univ := by
  unfold omega
  rw [← sum_union disjoint_compl_right, union_compl]

/-- Exactly one member of a complementary pair is chosen. -/
theorem chosen_compl (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) :
    Chosen r p₀ Uᶜ ↔ ¬ Chosen r p₀ U := by
  have h := omega_compl r U
  unfold Chosen
  constructor
  · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · omega
    · omega
    · omega
    · simp only [mem_compl] at h2; exact h2 h4
  · intro hn
    push Not at hn
    obtain ⟨h1, h2⟩ := hn
    by_cases hp : p₀ ∈ U
    · have : 2 * omega r U ≠ omega r univ := fun he => (h2 he) hp
      left; omega
    · rcases lt_or_eq_of_le (show omega r univ ≤ 2 * omega r U from h1) with hl | he
      · left; omega
      · right; refine ⟨by omega, by simpa using hp⟩

/-- The full character sum on the Boolean cube. -/
theorem chi_sum_univ (D : Finset (Fin L)) :
    ∑ U : Finset (Fin L), chi U D = if D = ∅ then (2 : ℚ) ^ L else 0 := by
  have hchi (U : Finset (Fin L)) : chi U D = ∏ p ∈ U, (if p ∈ D then (-1 : ℚ) else 1) := by
    unfold chi
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
  simp_rw [hchi]
  have hp := (prod_add (fun p => if p ∈ D then (-1 : ℚ) else 1) (fun _ => (1 : ℚ))
    (univ : Finset (Fin L))).symm
  simp only [prod_const_one, mul_one] at hp
  rw [← powerset_univ, hp]
  split_ifs with hD
  · subst hD; simp; norm_num
  · obtain ⟨p, hpD⟩ := nonempty_iff_ne_empty.mpr hD
    apply prod_eq_zero (mem_univ p)
    simp [hpD]

theorem chi_compl_even (U D : Finset (Fin L)) (hD : Even D.card) : chi Uᶜ D = chi U D := by
  unfold chi
  have hsplit : (Uᶜ ∩ D).card + (U ∩ D).card = D.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; by_cases hp : p ∈ U <;> simp [hp]
    · exact disjoint_left.mpr fun p h1 h2 => (mem_compl.mp (mem_inter.mp h1).1) (mem_inter.mp h2).1
  obtain ⟨k, hk⟩ := hD
  have hpar : (-1 : ℚ) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card = 1 := by
    rw [← pow_add, hsplit, hk, ← two_mul, pow_mul]; norm_num
  have hu : ((-1 : ℚ) ^ (U ∩ D).card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (Uᶜ ∩ D).card
      = (-1) ^ (Uᶜ ∩ D).card * ((-1) ^ (U ∩ D).card) ^ 2 := by rw [hu, mul_one]
    _ = ((-1) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card) * (-1) ^ (U ∩ D).card := by ring
    _ = _ := by rw [hpar, one_mul]

theorem chi_compl_odd (U D : Finset (Fin L)) (hD : Odd D.card) : chi Uᶜ D = -chi U D := by
  unfold chi
  have hsplit : (Uᶜ ∩ D).card + (U ∩ D).card = D.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; by_cases hp : p ∈ U <;> simp [hp]
    · exact disjoint_left.mpr fun p h1 h2 => (mem_compl.mp (mem_inter.mp h1).1) (mem_inter.mp h2).1
  have hpar : (-1 : ℚ) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card = -1 := by
    rw [← pow_add, hsplit]; exact hD.neg_one_pow
  have hu : ((-1 : ℚ) ^ (U ∩ D).card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (Uᶜ ∩ D).card
      = (-1) ^ (Uᶜ ∩ D).card * ((-1) ^ (U ∩ D).card) ^ 2 := by rw [hu, mul_one]
    _ = ((-1) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card) * (-1) ^ (U ∩ D).card := by ring
    _ = _ := by rw [hpar]; ring

/-- Summing over the chosen sets is half of the full sum on even sets. -/
theorem chosen_sum_even (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) (hD : Even D.card) :
    2 * ∑ U ∈ chosen r p₀, chi U D = ∑ U : Finset (Fin L), chi U D := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin L))) (Chosen r p₀)
    (fun U => chi U D)
  have hbij : ∑ U ∈ univ.filter (fun U => ¬ Chosen r p₀ U), chi U D =
      ∑ U ∈ chosen r p₀, chi U D := by
    apply sum_nbij' (fun U => Uᶜ) (fun U => Uᶜ)
    · intro U hU
      simp only [chosen, mem_filter, mem_univ, true_and] at hU ⊢
      exact (chosen_compl r p₀ U).mpr hU
    · intro U hU
      simp only [chosen, mem_filter, mem_univ, true_and] at hU ⊢
      rw [← compl_compl U] at hU
      exact (chosen_compl r p₀ Uᶜ).mp hU
    · intro U _; exact compl_compl U
    · intro U _; exact compl_compl U
    · intro U _; exact (chi_compl_even U D hD).symm
  rw [← hsplit, hbij, chosen, two_mul]

/-! ## Expansion into equality rectangles -/

/-- `χ_U` at the differing set of a pair, as a product of `2[equal]-1`. -/
theorem chi_expand (U D : Finset (Fin L)) :
    chi U D = ∑ J ∈ U.powerset,
      (2 : ℚ) ^ J.card * (-1) ^ (U.card - J.card) * (if Disjoint J D then 1 else 0) := by
  have hchi : chi U D = ∏ p ∈ U, ((if p ∈ D then 0 else 2) + (-1 : ℚ)) := by
    unfold chi
    rw [show (∏ p ∈ U, ((if p ∈ D then (0 : ℚ) else 2) + (-1 : ℚ))) =
        ∏ p ∈ U, (if p ∈ D then (-1 : ℚ) else 1) from
        prod_congr rfl fun p _ => by split_ifs <;> norm_num]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
  rw [hchi, prod_add]
  apply sum_congr rfl
  intro J hJ
  rw [mem_powerset] at hJ
  rw [prod_const, card_sdiff_of_subset hJ]
  by_cases hd : Disjoint J D
  · rw [if_pos hd, prod_congr rfl (fun p hp => if_neg (disjoint_left.mp hd hp)), prod_const]
    ring
  · rw [if_neg hd]
    obtain ⟨p, hpJ, hpD⟩ := not_disjoint_iff.mp hd
    rw [prod_eq_zero hpJ (by simp [hpD])]
    ring

/-- The coefficient of the equality monomial on `J`. -/
def coeff (r : Fin L → ℕ) (p₀ : Fin L) (J : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U ∈ (chosen r p₀).filter (fun U => J ⊆ U),
    (2 : ℚ) ^ J.card * (-1) ^ (U.card - J.card)

/-- The charged mask is the weighted sum of equality indicators. -/
theorem P_expand (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) :
    P r p₀ D = ∑ J : Finset (Fin L), coeff r p₀ J * (if Disjoint J D then 1 else 0) := by
  unfold P coeff
  simp_rw [chi_expand, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun J => (chosen r p₀).filter (fun U => J ⊆ U))]
  · apply sum_congr rfl; intro J _; apply sum_congr rfl; intro U _; ring
  · intro U J
    simp [mem_powerset]

/-! ## Weighted masks

A weight `x` on position sets gives the mask `Pw x D = 2^(1-L) ∑_U x(U) χ_U(D)`.
When `x(U) + x(Uᶜ) = 1` it is the label identity on even sets, and its
equality-monomial coefficients vanish off the sets below some `U` with
`x U ≠ 0`. The lighter-half mask above is the instance `x = ind r p₀`. -/

/-- Each complementary pair carries total weight one. -/
def Complementary (x : Finset (Fin L) → ℚ) : Prop := ∀ U, x U + x Uᶜ = 1

/-- The weighted mask. -/
def Pw (x : Finset (Fin L) → ℚ) (D : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U : Finset (Fin L), x U * chi U D

/-- The coefficient of the equality monomial on `J` in the weighted mask. -/
def coeffw (x : Finset (Fin L) → ℚ) (J : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U ∈ (univ : Finset (Finset (Fin L))).filter (fun U => J ⊆ U),
    x U * ((2 : ℚ) ^ J.card * (-1) ^ (U.card - J.card))

/-- On even differing sets a complementary weighted mask is the label identity. -/
theorem Pw_even (hL : 0 < L) {x : Finset (Fin L) → ℚ} (hx : Complementary x)
    (D : Finset (Fin L)) (hD : Even D.card) :
    Pw x D = if D = ∅ then 1 else 0 := by
  have hc : ∑ U : Finset (Fin L), x Uᶜ * chi U D = ∑ U : Finset (Fin L), x U * chi U D :=
    Fintype.sum_bijective compl compl_involutive.bijective _ _
      fun U => by rw [chi_compl_even U D hD]
  have h2 : 2 * ∑ U : Finset (Fin L), x U * chi U D = ∑ U : Finset (Fin L), chi U D := by
    rw [two_mul]
    nth_rewrite 2 [← hc]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    rw [← add_mul, hx U, one_mul]
  rw [chi_sum_univ] at h2
  unfold Pw
  have hpow : (2 : ℚ) ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  split_ifs at h2 ⊢ with hDe
  · have hs : ∑ U : Finset (Fin L), x U * chi U D = 2 ^ (L - 1) := by
      rw [hpow] at h2; linarith
    rw [hs, ← mul_pow]; norm_num
  · have hs : ∑ U : Finset (Fin L), x U * chi U D = 0 := by linarith
    rw [hs, mul_zero]

/-- The weighted mask is the weighted sum of equality indicators. -/
theorem Pw_expand (x : Finset (Fin L) → ℚ) (D : Finset (Fin L)) :
    Pw x D = ∑ J : Finset (Fin L), coeffw x J * (if Disjoint J D then 1 else 0) := by
  unfold Pw coeffw
  simp_rw [chi_expand, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ)
    (s' := fun J => (univ : Finset (Finset (Fin L))).filter (fun U => J ⊆ U))]
  · apply sum_congr rfl; intro J _; apply sum_congr rfl; intro U _; ring
  · intro U J
    simp [mem_powerset]

/-- A nonzero coefficient on `J` needs a weighted set above `J`. -/
theorem coeffw_ne_zero {x : Finset (Fin L) → ℚ} {J : Finset (Fin L)} (h : coeffw x J ≠ 0) :
    ∃ U, J ⊆ U ∧ x U ≠ 0 := by
  unfold coeffw at h
  obtain ⟨U, hU, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  simp only [mem_filter, mem_univ, true_and] at hU
  exact ⟨U, hU, left_ne_zero_of_mul hne⟩

/-- Band support: if every weighted set has `2ω(U) ≤ ω(univ) + b`, so does every
set with a nonzero coefficient. -/
theorem coeffw_band (r : Fin L → ℕ) (b : ℕ) {x : Finset (Fin L) → ℚ}
    (hx : ∀ U, x U ≠ 0 → 2 * omega r U ≤ omega r univ + b) {J : Finset (Fin L)}
    (h : coeffw x J ≠ 0) : 2 * omega r J ≤ omega r univ + b := by
  obtain ⟨U, hJU, hU⟩ := coeffw_ne_zero h
  have hmono : omega r J ≤ omega r U := sum_le_sum_of_subset hJU
  have := hx U hU
  omega

/-! ## The lighter-half weight -/

/-- The weight of the lighter-half mask: the indicator of the chosen sets. -/
def ind (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) : ℚ :=
  if Chosen r p₀ U then 1 else 0

theorem ind_compl (r : Fin L → ℕ) (p₀ : Fin L) : Complementary (ind r p₀) := fun U => by
  unfold ind
  by_cases h : Chosen r p₀ U
  · rw [if_pos h, if_neg ((chosen_compl r p₀ U).not.mpr (not_not.mpr h))]; norm_num
  · rw [if_neg h, if_pos ((chosen_compl r p₀ U).mpr h)]; norm_num

theorem ind_support (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) (h : ind r p₀ U ≠ 0) :
    2 * omega r U ≤ omega r univ + 0 := by
  unfold ind at h
  split_ifs at h with hc
  · unfold Chosen at hc; omega
  · exact absurd rfl h

theorem Pw_ind (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) :
    Pw (ind r p₀) D = P r p₀ D := by
  unfold Pw P chosen ind
  rw [sum_filter]
  refine congrArg _ (sum_congr rfl fun U _ => ?_)
  split_ifs <;> simp

theorem coeffw_ind (r : Fin L → ℕ) (p₀ : Fin L) (J : Finset (Fin L)) :
    coeffw (ind r p₀) J = coeff r p₀ J := by
  unfold coeffw coeff chosen ind
  rw [filter_filter, sum_filter, sum_filter]
  refine congrArg _ (sum_congr rfl fun U _ => ?_)
  by_cases h1 : J ⊆ U <;> by_cases h2 : Chosen r p₀ U <;> simp [h1, h2]

/-- On even differing sets the charged mask is the label identity. -/
theorem P_even (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) (hD : Even D.card) :
    P r p₀ D = if D = ∅ then 1 else 0 := by
  rw [← Pw_ind]
  exact Pw_even (Fin.pos p₀) (ind_compl r p₀) D hD

/-- Only light position sets carry a nonzero coefficient. -/
theorem coeff_support (r : Fin L → ℕ) (p₀ : Fin L) (J : Finset (Fin L))
    (h : coeff r p₀ J ≠ 0) : 2 * omega r J ≤ omega r univ := by
  rw [← coeffw_ind] at h
  exact coeffw_band r 0 (ind_support r p₀) h

/-! ## The lighter-half weight with split ties

The base weight of the selector (`x₀`): `1` on the strictly lighter member of each complementary
pair, `½` on both members of a tied pair, `0` on the heavier member. Unlike `ind`, it depends on
`U` only through its weight `ω(U)`, hence only through its block type when `r` is constant on
blocks. -/

/-- Twice the split-tie weight, as a word: `2·[2ω < Ω] + [2ω = Ω]`. -/
def half2 (r : Fin L → ℕ) (U : Finset (Fin L)) : ℕ :=
  (if 2 * omega r U < omega r univ then 2 else 0) + (if 2 * omega r U = omega r univ then 1 else 0)

/-- The split-tie lighter-half weight. -/
def half (r : Fin L → ℕ) (U : Finset (Fin L)) : ℚ := (half2 r U : ℚ) / 2

theorem half2_le (r : Fin L → ℕ) (U : Finset (Fin L)) : half2 r U ≤ 2 := by
  unfold half2; split_ifs <;> omega

theorem half_compl (r : Fin L → ℕ) : Complementary (half r) := fun U => by
  have h := omega_compl r U
  unfold half half2
  by_cases h1 : 2 * omega r U < omega r univ
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  · by_cases h2 : 2 * omega r U = omega r univ
    · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega)]; norm_num
    · rw [if_neg h1, if_neg h2, if_pos (by omega), if_neg (by omega)]; norm_num

theorem half_support (r : Fin L → ℕ) (U : Finset (Fin L)) (h : half r U ≠ 0) :
    2 * omega r U ≤ omega r univ + 0 := by
  unfold half half2 at h
  by_contra hc
  rw [if_neg (by omega), if_neg (by omega)] at h
  simp at h

/-- Charged sets of the split-tie weight are light. -/
theorem coeffw_half_support (r : Fin L → ℕ) (J : Finset (Fin L)) (h : coeffw (half r) J ≠ 0) :
    2 * omega r J ≤ omega r univ + 0 :=
  coeffw_band r 0 (half_support r) h

end Multiscale.ChargedMask
