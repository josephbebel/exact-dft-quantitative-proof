import Submission.Selector.Krawtchouk
import Submission.Selector.Extract

/-!
# Rational row rank of the selected Krawtchouk rows

interpolation.md, "One binomial identity" and "A certificate for each extreme coefficient".
Block length `n = 2^j - 1`, `d` blocks. Count vectors and order vectors are `Fin d → ℕ`.

* `ord : ℕ → ℕ` lists the counts of one block in the selected order (decreasing mass), and
  `start k` is the left end of the prefix `{ord 0, …, ord k}`, assumed to contain the integer
  interval `[start k, start k + k]` (`hprefix`).
* `I` is a lower set of order vectors, `B` the column set (the band), and every `k ∈ I` has a
  difference cube inside `B` (`CubeHyp`).

Conclusion (`typeRows_linearIndependent`): the rows `u ↦ A_{ord ∘ k, u}`, `k ∈ I`, restricted
to the columns `B`, are linearly independent over `ℚ`.
-/

namespace Selector

open Polynomial Finset

theorem box_sum_coeff (n l k u : ℕ) (hlk : l + k ≤ n) :
    ∑ j ∈ range (k + 1), ((-1) ^ j * (k.choose j : ℤ)) * (kraw n (l + j)).coeff u =
      2 ^ k * (boxPoly n l k).coeff u := by
  have := congrArg (fun p => p.coeff u) (box_sum n l k hlk)
  simp only [finsetSum_coeff] at this
  convert this using 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show ((-1 : ℤ[X]) ^ j * (k.choose j : ℤ[X])) = C ((-1) ^ j * (k.choose j : ℤ)) by simp,
      coeff_C_mul]
  · rw [show (2 : ℤ[X]) ^ k = C (2 ^ k) by simp, coeff_C_mul]

variable {d : ℕ}

/-- The type matrix entry `A_{h,u} = ∏_i [z^{u_i}] (1-z)^{h_i} (1+z)^{n-h_i}`. -/
noncomputable def typeEntry (n : ℕ) (h u : Fin d → ℕ) : ℤ :=
  ∏ i, (kraw n (h i)).coeff (u i)

/-- The reduced row entry `∏_i [z^{u_i}] z^{k_i} (1-z)^{l_i} (1+z)^{n-l_i-k_i}`. -/
noncomputable def redEntry (n : ℕ) (l k u : Fin d → ℕ) : ℤ :=
  ∏ i, (boxPoly n (l i) (k i)).coeff (u i)

/-- The row of difference type `h`, restricted to the columns `B`. -/
noncomputable def typeRow (n : ℕ) (B : Finset (Fin d → ℕ)) (h : Fin d → ℕ) : B → ℚ :=
  fun u => (typeEntry n h u.1 : ℚ)

/-- The reduced row, restricted to the columns `B`. -/
noncomputable def redRow (n : ℕ) (B : Finset (Fin d → ℕ)) (l k : Fin d → ℕ) : B → ℚ :=
  fun u => (redEntry n l k u.1 : ℚ)

theorem redEntry_box_sum (n : ℕ) (l k u : Fin d → ℕ) (hlk : ∀ i, l i + k i ≤ n) :
    2 ^ (∑ i, k i) * redEntry n l k u =
      ∑ J ∈ Fintype.piFinset (fun i => range (k i + 1)),
        (∏ i, ((-1) ^ (J i) * ((k i).choose (J i) : ℤ))) * typeEntry n (l + J) u := by
  unfold redEntry typeEntry
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  simp_rw [← box_sum_coeff n _ _ _ (hlk _)]
  rw [prod_univ_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [← prod_mul_distrib]
  rfl

theorem redRow_mem_span (n : ℕ) (B : Finset (Fin d → ℕ)) (l k : Fin d → ℕ)
    (hlk : ∀ i, l i + k i ≤ n) (V : Submodule ℚ (B → ℚ))
    (hV : ∀ J : Fin d → ℕ, (∀ i, J i ≤ k i) → typeRow n B (l + J) ∈ V) :
    redRow n B l k ∈ V := by
  have hvec : ((2 : ℚ) ^ (∑ i, k i)) • redRow n B l k =
      ∑ J ∈ Fintype.piFinset (fun i => range (k i + 1)),
        ((∏ i, ((-1) ^ (J i) * ((k i).choose (J i) : ℤ)) : ℤ) : ℚ) • typeRow n B (l + J) := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, redRow, typeRow]
    have := congrArg (fun z : ℤ => (z : ℚ)) (redEntry_box_sum n l k u.1 hlk)
    push_cast at this ⊢
    rw [this]
  have h2 : ((2 : ℚ) ^ (∑ i, k i)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have : redRow n B l k = ((2 : ℚ) ^ (∑ i, k i))⁻¹ • ((2 : ℚ) ^ (∑ i, k i)) • redRow n B l k := by
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [this, hvec]
  refine V.smul_mem _ (V.sum_mem fun J hJ => V.smul_mem _ (hV J fun i => ?_))
  have := Fintype.mem_piFinset.mp hJ i
  exact Nat.lt_succ_iff.mp (mem_range.mp this)

/-- Descent: if every solution is even and halves to a solution, all solutions vanish. -/
theorem int_descent {ι : Type*} (P : (ι → ℤ) → Prop)
    (hP : ∀ G, P G → (∀ k, 2 ∣ G k) ∧ P (fun k => G k / 2)) : ∀ G, P G → ∀ k, G k = 0 := by
  have hpow : ∀ m : ℕ, ∀ G, P G → ∀ k, (2 : ℤ) ^ m ∣ G k := by
    intro m
    induction m with
    | zero => intro G _ k; simp
    | succ m ih =>
      intro G hG k
      obtain ⟨h2, hhalf⟩ := hP G hG
      have := ih _ hhalf k
      obtain ⟨c, hc⟩ := h2 k
      rw [hc, Int.mul_ediv_cancel_left _ two_ne_zero] at this
      rw [hc, pow_succ, mul_comm ((2 : ℤ) ^ m) 2]
      exact mul_dvd_mul_left 2 this
  intro G hG k
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hpow (G k).natAbs G hG k)
  rw [Int.natAbs_pow]
  simpa using Nat.lt_two_pow_self

/-- The reduced rows of an order vector use the counts `start (k i) .. start (k i) + k i`. -/
noncomputable def redRowOf (n : ℕ) (B : Finset (Fin d → ℕ)) (start : ℕ → ℕ) (k : Fin d → ℕ) :
    B → ℚ :=
  redRow n B (fun i => start (k i)) k

theorem coeff_Y_eq_redEntry (j : ℕ) (start : ℕ → ℕ) (k u : Fin d → ℕ)
    (hlk : ∀ i, start (k i) + k i ≤ 2 ^ j - 1) (hu : ∀ i, u i ≤ 2 ^ j - 1) :
    (Y u).coeff (Finsupp.equivFunOnFinite.symm k) =
      ((redEntry (2 ^ j - 1) (fun i => start (k i)) k u : ℤ) : ZMod 2) := by
  rw [coeff_Y, redEntry, Int.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [boxPoly_coeff_mod_two j _ _ _ (hlk i) (hu i)]
  rfl

/-- **Rational independence of the reduced rows** from the cube hypothesis. -/
theorem redRows_linearIndependent (j : ℕ) (start : ℕ → ℕ) (I B : Finset (Fin d → ℕ))
    (r : Fin d → ℕ) (hstart : ∀ k ∈ I, ∀ i, start (k i) + k i ≤ 2 ^ j - 1)
    (hBbox : ∀ u ∈ B, ∀ i, u i ≤ 2 ^ j - 1)
    (hcube : ∀ k ∈ I, CubeHyp (↑B : Set (Fin d → ℕ)) r (Finsupp.equivFunOnFinite.symm k)) :
    LinearIndependent ℚ (fun k : I => redRowOf (2 ^ j - 1) B start k.1) := by
  classical
  set n := 2 ^ j - 1
  -- integer relations
  set P : (I → ℤ) → Prop := fun G =>
    ∀ u ∈ B, ∑ k : I, G k * redEntry n (fun i => start (k.1 i)) k.1 u = 0 with hPdef
  have hdesc : ∀ G, P G → (∀ k, 2 ∣ G k) ∧ P (fun k => G k / 2) := by
    intro G hG
    have heven : ∀ k, 2 ∣ G k := by
      let e : (Fin d → ℕ) ↪ (Fin d →₀ ℕ) :=
        ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
      let a : (Fin d →₀ ℕ) → ZMod 2 := fun κ => if h : ⇑κ ∈ I then (G ⟨⇑κ, h⟩ : ZMod 2) else 0
      have hcube' : ∀ κ ∈ I.map e, CubeHyp (↑B : Set (Fin d → ℕ)) r κ := by
        intro κ hκ
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hκ
        exact hcube k hk
      have hrel : ∀ u ∈ (↑B : Set (Fin d → ℕ)),
          ∑ κ ∈ I.map e, a κ * (Y u).coeff κ = 0 := by
        intro u hu
        rw [sum_map]
        have hsum := congrArg (fun z : ℤ => (z : ZMod 2)) (hG u hu)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hsum
        rw [← hsum, ← sum_coe_sort I]
        refine sum_congr rfl fun k _ => ?_
        have hk : (⇑(e k.1)) = k.1 := by simp [e]
        simp only [a]
        have he : e k.1 = Finsupp.equivFunOnFinite.symm k.1 := rfl
        rw [dite_eq_left (by rw [hk]; exact k.2)]
        congr 1
        rw [he]
        exact coeff_Y_eq_redEntry j start k.1 u (hstart k.1 k.2) (hBbox u hu)
      have hz := modTwo_independent (↑B : Set (Fin d → ℕ)) r (I.map e) hcube' a hrel
      intro k
      have := hz (e k.1) (mem_map_of_mem e k.2)
      have hk : (⇑(e k.1)) = k.1 := by simp [e]
      simp only [a] at this
      rw [dite_eq_left (by rw [hk]; exact k.2)] at this
      have hkk : (⟨⇑(e k.1), (by rw [hk]; exact k.2)⟩ : I) = k := Subtype.ext hk
      rw [hkk] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
    refine ⟨heven, fun u hu => ?_⟩
    have h2 : (2 : ℤ) * ∑ k : I, G k / 2 * redEntry n (fun i => start (k.1 i)) k.1 u = 0 := by
      rw [mul_sum, ← hG u hu]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Int.mul_ediv_cancel' (heven k)]
    simpa using h2
  have hzero := int_descent P hdesc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- clear denominators
  set D : ℕ := ∏ k : I, (g k).den with hD
  have hDpos : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact prod_ne_zero_iff.mpr fun k _ => by exact_mod_cast (g k).den_nz
  have hdvd : ∀ k : I, (g k).den ∣ D := fun k => dvd_prod_of_mem _ (mem_univ k)
  set G : I → ℤ := fun k => (g k).num * ((D / (g k).den : ℕ) : ℤ) with hG
  have hGq : ∀ k, (G k : ℚ) = g k * D := by
    intro k
    have hc : (g k).den * (D / (g k).den) = D := Nat.mul_div_cancel' (hdvd k)
    simp only [hG, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, hc]
  have hPG : P G := by
    intro u hu
    have := congrFun hg ⟨u, hu⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, redRowOf,
      redRow] at this
    have hq : ((∑ k : I, G k * redEntry n (fun i => start (k.1 i)) k.1 u : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hGq]
      calc ∑ x : I, g x * D * (redEntry n (fun i => start (x.1 i)) x.1 u : ℚ)
          = D * ∑ x : I, g x * (redEntry n (fun i => start (x.1 i)) x.1 u : ℚ) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    exact_mod_cast hq
  intro k
  have := hzero G hPG k
  have h2 := hGq k
  rw [this, Int.cast_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_right hDpos

/-- **Rational independence of the selected type rows** (interpolation.md, "The necessary
rank statement"): for `n = 2^j - 1`, a lower set `I` of order vectors, prefix intervals for the
per-block order `ord`, and a difference cube in `B` for every `k ∈ I`, the rows
`u ↦ A_{ord ∘ k, u}` (`k ∈ I`) restricted to `B` are linearly independent over `ℚ`. -/
theorem typeRows_linearIndependent (j : ℕ) (ord start : ℕ → ℕ)
    (hstart : ∀ k ≤ 2 ^ j - 1, start k + k ≤ 2 ^ j - 1)
    (hprefix : ∀ k ≤ 2 ^ j - 1, ∀ h, start k ≤ h → h ≤ start k + k → ∃ k' ≤ k, ord k' = h)
    (I B : Finset (Fin d → ℕ)) (r : Fin d → ℕ)
    (hIlow : ∀ k ∈ I, ∀ k', k' ≤ k → k' ∈ I) (hIbox : ∀ k ∈ I, ∀ i, k i ≤ 2 ^ j - 1)
    (hBbox : ∀ u ∈ B, ∀ i, u i ≤ 2 ^ j - 1)
    (hcube : ∀ k ∈ I, CubeHyp (↑B : Set (Fin d → ℕ)) r (Finsupp.equivFunOnFinite.symm k)) :
    LinearIndependent ℚ (fun k : I => typeRow (2 ^ j - 1) B (fun i => ord (k.1 i))) := by
  classical
  set n := 2 ^ j - 1
  set A := fun k : I => typeRow n B (fun i => ord (k.1 i)) with hA
  have hR := redRows_linearIndependent j start I B r
    (fun k hk i => hstart _ (hIbox k hk i)) hBbox hcube
  have hspan : ∀ k : I, redRowOf n B start k.1 ∈ Submodule.span ℚ (Set.range A) := by
    intro k
    apply redRow_mem_span n B _ k.1 (fun i => hstart _ (hIbox k.1 k.2 i))
    intro J hJ
    have hex : ∀ i, ∃ k' ≤ k.1 i, ord k' = start (k.1 i) + J i := fun i =>
      hprefix _ (hIbox k.1 k.2 i) _ (Nat.le_add_right _ _) (Nat.add_le_add_left (hJ i) _)
    choose k' hk'le hk'eq using hex
    have hk'I : k' ∈ I := hIlow k.1 k.2 k' (fun i => hk'le i)
    have : typeRow n B ((fun i => start (k.1 i)) + J) = A ⟨k', hk'I⟩ := by
      simp only [hA]; congr 1; funext i; simp [hk'eq i]
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span] at hR ⊢
  apply le_antisymm
  · rw [hR]
    unfold Set.finrank
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hspan k
  · exact finrank_range_le_card A

end Selector
