import Submission.Selector.Main
import Submission.Selector.MassOrder
import Submission.Selector.Characters

/-!
# The selector mask at the mass cutoff

Specializes `selector_mask_of_allocationHyp` to the decreasing-mass order of entropy.md
(`massOrd`) and the lower set `{k : ∑_i e_{k_i} ≤ c d ln 2}` where `e_k = orderEntropy n k`
is computed from the sorted masses (`massSorted`). The conclusion is stated directly in terms of
difference types: the mask vanishes at every odd type `h` with `∑_i -ln(π(h_i))/n ≤ c d ln 2`,
i.e. `π(h) = ∏_i π(h_i) ≥ 2^{-c L}`, where `π(h_i) = 2^{h_i} C(n,h_i) / 3^n`.
-/

namespace Selector

open Finset

variable {n : ℕ}

theorem massOrd_injOn (hn : 1 ≤ n) : Set.InjOn (massOrd n) ↑(range (n + 1)) := by
  classical
  apply Finset.injOn_of_card_image_eq
  have : (range (n + 1)).image (massOrd n) = range (n + 1) := by
    ext h
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact Nat.lt_succ_of_le (massOrd_le hn k (by omega))
    · intro hh
      obtain ⟨k, hk, e⟩ := massOrd_surj hn h (by omega)
      exact ⟨k, by omega, e⟩
  rw [this]

theorem massSorted_eq (hn : 1 ≤ n) :
    massSorted n = (List.range (n + 1)).map (fun k => mass n (massOrd n k)) := by
  classical
  apply List.Perm.eq_of_pairwise (le := fun a b => b ≤ a)
  · intro a b _ _ h1 h2; omega
  · have := List.pairwise_mergeSort (le := fun a b => decide (b ≤ a))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((List.range (n + 1)).map fun h => 2 ^ h * n.choose h)
    simpa [massSorted] using this
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [List.length_range] at hk
    simp only [List.getElem_range]
    exact mass_massOrd_anti hn hik.le (by omega)
  · unfold massSorted
    refine (List.mergeSort_perm _ _).trans ?_
    have hp : ((List.range (n + 1)).map (massOrd n)).Perm (List.range (n + 1)) := by
      apply List.perm_of_nodup_nodup_toFinset_eq
      · refine List.Nodup.map_on (fun x hx y hy e => ?_) List.nodup_range
        exact massOrd_injOn hn (by simpa using hx) (by simpa using hy) e
      · exact List.nodup_range
      · ext h
        simp only [List.mem_toFinset, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact Nat.lt_succ_of_le (massOrd_le hn k (by omega))
        · intro hh
          obtain ⟨k, hk, e⟩ := massOrd_surj hn h (by omega)
          exact ⟨k, by omega, e⟩
    rw [show (fun h => 2 ^ h * n.choose h) = mass n from rfl,
      show (fun k => mass n (massOrd n k)) = mass n ∘ massOrd n from rfl, ← List.map_map]
    exact (hp.map (mass n)).symm

theorem mass_pos (h : ℕ) (hh : h ≤ n) : 0 < mass n h :=
  Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos hh)

theorem orderEntropy_eq (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    orderEntropy n k = -Real.log ((mass n (massOrd n k) : ℝ) / 3 ^ n) / n := by
  unfold orderEntropy
  rw [massSorted_eq hn, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem orderEntropy_mono (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    orderEntropy n a ≤ orderEntropy n b := by
  rw [orderEntropy_eq hn a (by omega), orderEntropy_eq hn b hb]
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  apply div_le_div_of_nonneg_right _ hpos.le
  apply neg_le_neg
  apply Real.log_le_log
  · exact div_pos (by exact_mod_cast mass_pos _ (massOrd_le hn b hb)) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast mass_massOrd_anti hn hab hb

/-- **The selector mask at the mass cutoff** (block length `n = 2^j - 1`, `j ≥ 1`). Suppose the
fractional allocation (`AllocationHyp`, on the first `d'` sites) exists for every order vector
`k ∈ [0,n]^d` with `∑_i e_{k_i} ≤ c d ln 2` — this is the conclusion of entropy.md's statement
(`EntropyStatement`) — and the band half-width `β` covers the rounding budget. Then every weight
function `x₀` on count types can be modified inside the band `|∑ w_i (u_i - n/2)| ≤ β` so that
complementary sums are preserved, the mask is unchanged at every even difference type, and the
mask vanishes at every odd difference type `h` of mass `∏_i π(h_i) ≥ 2^{-c d n}`. -/
theorem selector_mask_at_cutoff {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (c : ℝ)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ c * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    ∃ x : (Fin d → ℕ) → ℚ,
      (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Even (∑ i, h i) →
        typeMask (2 ^ j - 1) x h = typeMask (2 ^ j - 1) x₀ h) ∧
      (∀ h, (∀ i, h i ≤ 2 ^ j - 1) → Odd (∑ i, h i) →
        ∑ i, -Real.log ((mass (2 ^ j - 1) (h i) : ℝ) / 3 ^ (2 ^ j - 1)) / (2 ^ j - 1 : ℕ) ≤
          c * d * Real.log 2 →
        typeMask (2 ^ j - 1) x h = 0) := by
  classical
  set n := 2 ^ j - 1 with hndef
  have hn : 1 ≤ n := by
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  set I := (box d n).filter fun k => ∑ i, orderEntropy n (k i) ≤ c * d * Real.log 2 with hI
  have hIbox : ∀ k ∈ I, ∀ i, k i ≤ n := fun k hk => mem_box.mp (mem_filter.mp hk).1
  have hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I := by
    intro k hk k' hk'
    obtain ⟨hkb, hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_box.mpr fun i => (hk' i).trans (mem_box.mp hkb i), ?_⟩
    refine le_trans (sum_le_sum fun i _ => ?_) hke
    exact orderEntropy_mono hn (hk' i) (mem_box.mp hkb i)
  obtain ⟨x, h1, h2, h3, h4⟩ := selector_mask_of_allocationHyp hd j (massOrd n) (massStart n)
    (fun k hk => massOrd_le hn k hk) (fun k hk => massStart_add_le hn k hk)
    (fun k _ h h1 h2 => massOrd_prefix k h h1 h2) I hIlow hIbox layer t w E W η β maxLen hW hw1
    hη (fun k hk => halloc k (hIbox k hk) (mem_filter.mp hk).2) hβ x₀
  refine ⟨x, h1, h2, h3, fun h hh hodd hmass => ?_⟩
  have hex : ∀ i, ∃ k ≤ n, massOrd n k = h i := fun i => massOrd_surj hn (h i) (hh i)
  choose k hkn hkh using hex
  have hkI : k ∈ I := by
    refine mem_filter.mpr ⟨mem_box.mpr hkn, ?_⟩
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) hmass
    rw [orderEntropy_eq hn _ (hkn i), hkh i]
  have := h4 k hkI (by simpa [hkh] using hodd)
  simpa [hkh] using this

/-- **The selector mask at the mass cutoff, character form.** Same hypotheses as
`selector_mask_at_cutoff`. The modified weights `x` give a character mask
`P(D) = 2^{1-L} ∑_U x(type U) χ_U(D)` that agrees with the unmodified mask on every difference
`D` of even size, and vanishes on every difference `D` of odd size whose count type has mass
`∏_i π(|D_i|) ≥ 2^{-c d n}`. Moreover `x = x₀` outside the band and `x(u) + x(n-u)` is preserved. -/
theorem selector_charMask_at_cutoff {d d' : ℕ} (hd : d' ≤ d) (j : ℕ) (hj : 1 ≤ j) (c : ℝ)
    (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ) (E W η β : ℝ) (maxLen : ℕ)
    (hW : 0 ≤ W) (hw1 : ∀ i, |w i| ≤ 1)
    (hη : ∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η)
    (halloc : ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ c * d * Real.log 2 →
      AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / (2 ^ j - 1 : ℕ)) E maxLen)
    (hβ : ((2 ^ j - 1 : ℕ) * W * E + η * d' * (2 ^ j - 1 : ℕ) + d' * (4 * d' + 1) ^ maxLen +
        (2 ^ j - 1 : ℕ) * (d - d')) / 2 + (∑ i, |w i|) / 2 ≤ β)
    (x₀ : (Fin d → ℕ) → ℚ) :
    ∃ x : (Fin d → ℕ) → ℚ,
      (∀ u ∉ weightedBand d (2 ^ j - 1) w β, x u = x₀ u) ∧
      (∀ u ∈ box d (2 ^ j - 1),
        x u + x (compl (2 ^ j - 1) u) = x₀ u + x₀ (compl (2 ^ j - 1) u)) ∧
      (∀ D : Fin d → Finset (Fin (2 ^ j - 1)), Even (∑ i, (D i).card) →
        charMask x D = charMask x₀ D) ∧
      (∀ D : Fin d → Finset (Fin (2 ^ j - 1)), Odd (∑ i, (D i).card) →
        ∑ i, -Real.log ((mass (2 ^ j - 1) (D i).card : ℝ) / 3 ^ (2 ^ j - 1)) /
          (2 ^ j - 1 : ℕ) ≤ c * d * Real.log 2 →
        charMask x D = 0) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := selector_mask_at_cutoff hd j hj c layer t w E W η β maxLen hW hw1
    hη halloc hβ x₀
  have hbox : ∀ D : Fin d → Finset (Fin (2 ^ j - 1)), ∀ i, countType D i ≤ 2 ^ j - 1 :=
    fun D i => by have := card_le_univ (D i); simpa [countType] using this
  refine ⟨x, h1, h2, fun D hD => ?_, fun D hD hm => ?_⟩
  · rw [charMask_eq, charMask_eq, h3 _ (hbox D) hD]
  · rw [charMask_eq, h4 _ (hbox D) hD hm, mul_zero]

/-- The conclusion of entropy.md's statement supplies the allocation hypothesis of
`selector_mask_at_cutoff` / `selector_charMask_at_cutoff` for `d' = KN` retained sites, layers
`i % K + 1`, reference weights `a + ⌊i/K⌋/N`, error budget `δ d` and `maxLen = 8N`. -/
theorem halloc_of_entropyStatement {K D : ℕ} {aStar cutoff δ : ℝ}
    (hE : EntropyStatement K D aStar cutoff δ) {d : ℕ} (hd1 : D ≤ d) (hd2 : d ≤ 3 * D)
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ k : Fin d → ℕ, (∀ i, k i ≤ 2 ^ j - 1) →
      ∑ i, orderEntropy (2 ^ j - 1) (k i) ≤ cutoff * d * Real.log 2 →
      AllocationHyp (retained K d) (gridLayer K _)
        (gridWeight K (gridSize K d) (gridStart (gridSize K d) aStar) _)
        (fun i => (k (Fin.castLE (retained_le K d) i) : ℝ) / (2 ^ j - 1 : ℕ))
        (δ * d) (8 * gridSize K d) := by
  have hn : 1 ≤ 2 ^ j - 1 := by
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact fun k hk hs => hE d (2 ^ j - 1) hd1 hd2 hn k hk hs

end Selector
