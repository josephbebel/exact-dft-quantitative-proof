import Submission.Selector.PriceCyclic

/-!
# Sublevel growth on the lattice (entropy.md, eq. (3), combinatorial core)

Indices are integers in `[0, N)`. `A ⊆ B` are the strict sublevels at `s ≤ t`, and `S` is the
strict sublevel at `t + 2s`. The price argument shows that `S` contains every index
`b + a - a' + e` (`b ∈ B`, `a, a' ∈ A`, `e ∈ {0,1}`) in range. Also `S` misses some index,
because `t + 2s ≤ P`. Then `|S| ≥ |B| + |A| - 1`, which is (3) after dividing by `N`.

The proof is the one in entropy.md "Counting sublevels". Reduce `B ∩ [u,v)` and
`A ∩ [u,v) - u` modulo `L = v - u`, where `u = min A` and `v = max A`. Apply `cyclic_growth`
and lift each residue back into `S ∩ [u,v)`. If that hull is incomplete we are done.
Otherwise use the first missing index `x` beyond `v` (or the last one below `u`): the
translate `x - v + A` (or `x - u + A`) gives `|A| - 1` new indices of `S \ B`.
-/

namespace Selector

open Finset Pointwise

variable (N : ℤ) (A B S : Finset ℤ)

/-- The closure hypothesis of the sublevel argument. -/
def SublevelClosed : Prop :=
  ∀ b ∈ B, ∀ a ∈ A, ∀ a' ∈ A, ∀ e : ℤ, 0 ≤ e → e ≤ 1 → 0 ≤ b + a - a' + e →
    b + a - a' + e < N → b + a - a' + e ∈ S

variable {N A B S}

/-- `|A| - 1` new indices from a translate of `A` ending at a missing index `x`. -/
theorem card_add_le_of_translate (hBS : B ⊆ S) (x c : ℤ) (hx : x ∉ S)
    (hT : ∀ a ∈ A, a + c ≠ x → a + c ∈ S ∧ a + c ∉ B) :
    B.card + A.card ≤ S.card + 1 := by
  classical
  set T := A.image (· + c)
  have hTc : T.card = A.card := card_image_of_injective _ (add_left_injective c)
  have hsub : T.erase x ⊆ S \ B := by
    intro y hy
    obtain ⟨hyx, hyT⟩ := mem_erase.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hyT
    obtain ⟨h1, h2⟩ := hT a ha hyx
    exact mem_sdiff.mpr ⟨h1, h2⟩
  have h1 := card_le_card hsub
  have h2 : T.card ≤ (T.erase x).card + 1 := by
    by_cases hxT : x ∈ T
    · rw [card_erase_of_mem hxT]; omega
    · rw [erase_eq_of_notMem hxT]; omega
  have h3 := card_sdiff_add_card_eq_card hBS
  omega

theorem sublevel_growth (hAB : A ⊆ B) (hBS : B ⊆ S) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < N)
    (hmiss : ∃ x, 0 ≤ x ∧ x < N ∧ x ∉ S) (hclos : SublevelClosed N A B S) :
    B.card + A.card ≤ S.card + 1 := by
  classical
  have hBS' := card_le_card hBS
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]; omega
  set u := A.min' hA
  set v := A.max' hA
  have hu : u ∈ A := min'_mem A hA
  have hv : v ∈ A := max'_mem A hA
  have huA : ∀ a ∈ A, u ≤ a := fun a ha => min'_le A a ha
  have hvA : ∀ a ∈ A, a ≤ v := fun a ha => le_max' A a ha
  have huN := hS u (hBS (hAB hu))
  have hvN := hS v (hBS (hAB hv))
  rcases eq_or_lt_of_le (min'_le_max' A hA) with huv | huv
  · -- `|A| = 1`
    have : A.card ≤ 1 := by
      rw [card_le_one]; intro a ha b hb
      have := huA a ha; have := hvA a ha; have := huA b hb; have := hvA b hb
      change u = v at huv; omega
    omega
  -- the closure, specialized
  have hcl : ∀ b ∈ B, ∀ a ∈ A, ∀ a' ∈ A, ∀ e : ℤ, 0 ≤ e → e ≤ 1 → 0 ≤ b + a - a' + e →
      b + a - a' + e < N → b + a - a' + e ∈ S := hclos
  set I := Ico u v
  have hIS : ∀ y ∈ I, 0 ≤ y ∧ y < N := by
    intro y hy; rw [mem_Ico] at hy; omega
  set L : ℕ := (v - u).toNat with hL
  have hL1 : 1 ≤ L := by omega
  have hLz : (L : ℤ) = v - u := by omega
  haveI : NeZero L := ⟨by omega⟩
  set c : ℤ → ZMod L := fun z => (z : ZMod L)
  have hcinj : Set.InjOn c I := by
    intro x hx y hy hxy
    rw [coe_Ico, Set.mem_Ico] at hx hy
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y L).mp hxy
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    omega
  have hcL : c (v - u) = 0 := by
    simp only [c]; rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hLz]
  set X := (B ∩ I).image c
  set Y := (A ∩ I).image (fun a => c (a - u))
  have hXc : X.card = (B ∩ I).card :=
    card_image_of_injOn (hcinj.mono (by intro z hz; exact (mem_inter.mp hz).2))
  have hYc : Y.card = (A ∩ I).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    simp only [c, Int.cast_sub] at hxy
    exact hcinj (mem_inter.mp hx).2 (mem_inter.mp hy).2 (by simpa [c] using hxy)
  have hAI : (A ∩ I).card + 1 = A.card := by
    have : A ∩ I = A.erase v := by
      ext a; simp only [mem_inter, mem_Ico, mem_erase, I]
      constructor
      · rintro ⟨ha, -, h⟩; exact ⟨by omega, ha⟩
      · rintro ⟨h, ha⟩; exact ⟨ha, huA a ha, lt_of_le_of_ne (hvA a ha) h⟩
    rw [this, card_erase_of_mem hv]
    have := card_pos.mpr hA; omega
  -- lifting the residues
  have hlift : X + Y + {0, 1} ⊆ (S ∩ I).image c := by
    intro ρ hρ
    simp only [mem_add, mem_insert, mem_singleton] at hρ
    obtain ⟨w, ⟨xx, hxx, yy, hyy, rfl⟩, e, he, rfl⟩ := hρ
    obtain ⟨b, hbBI, rfl⟩ := mem_image.mp hxx
    obtain ⟨a, haAI, rfl⟩ := mem_image.mp hyy
    obtain ⟨hb, hbI⟩ := mem_inter.mp hbBI
    obtain ⟨ha, haI⟩ := mem_inter.mp haAI
    rw [mem_Ico] at hbI haI
    obtain ⟨ee, hee0, hee1, rfl⟩ : ∃ ee : ℤ, 0 ≤ ee ∧ ee ≤ 1 ∧ e = c ee := by
      rcases he with rfl | rfl
      · exact ⟨0, le_rfl, by norm_num, by simp [c]⟩
      · exact ⟨1, by norm_num, le_rfl, by simp [c]⟩
    by_cases hs : b + a - u + ee < v
    · refine mem_image.mpr ⟨b + a - u + ee, mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hcl b hb a ha u hu ee hee0 hee1 (by omega) (by omega)
      · rw [mem_Ico]; omega
      · simp only [c]; push_cast; ring
    · refine mem_image.mpr ⟨b + a - v + ee, mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hcl b hb a ha v hv ee hee0 hee1 (by omega) (by omega)
      · rw [mem_Ico]; omega
      · have : c (b + a - v + ee) = c (b + a - u + ee) - c (v - u) := by
          simp only [c]; push_cast; ring
        rw [this, hcL, sub_zero]; simp only [c]; push_cast; ring
  have hXne : X.Nonempty := ⟨c u, mem_image.mpr ⟨u, mem_inter.mpr ⟨hAB hu, by
    rw [mem_Ico]; omega⟩, rfl⟩⟩
  have hYne : Y.Nonempty := ⟨c (u - u), mem_image.mpr ⟨u, mem_inter.mpr ⟨hu, by
    rw [mem_Ico]; omega⟩, rfl⟩⟩
  have hcyc := cyclic_growth _ X Y rfl hXne hYne
  have hSI : min L ((B ∩ I).card + (A ∩ I).card) ≤ (S ∩ I).card := by
    rw [← hXc, ← hYc]
    exact hcyc.trans ((card_le_card hlift).trans card_image_le)
  have hIcard : I.card = L := by simp only [I, Int.card_Ico, hL]
  by_cases hfull : (S ∩ I).card < L
  · -- incomplete hull
    have h1 : (B ∩ I).card + (A ∩ I).card ≤ (S ∩ I).card := by
      rcases min_choice L ((B ∩ I).card + (A ∩ I).card) with h | h <;> rw [h] at hSI <;> omega
    have h2 := card_sdiff_add_card_inter B I
    have h3 := card_sdiff_add_card_inter S I
    have h4 : (B \ I).card ≤ (S \ I).card :=
      card_le_card (sdiff_subset_sdiff hBS le_rfl)
    omega
  · -- full hull: `[u, v] ⊆ S`
    push Not at hfull
    have hIsub : I ⊆ S := by
      have : S ∩ I = I := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← this]; exact inter_subset_left
    have hUV : ∀ y, u ≤ y → y ≤ v → y ∈ S := by
      intro y h1 h2
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact hBS (hAB hv)
      · exact hIsub (mem_Ico.mpr ⟨h1, h2⟩)
    obtain ⟨x₀, hx₀0, hx₀N, hx₀S⟩ := hmiss
    by_cases hright : ∃ y, v < y ∧ y < N ∧ y ∉ S
    · set M := (Ioo v N).filter (· ∉ S)
      have hMne : M.Nonempty := by
        obtain ⟨y, h1, h2, h3⟩ := hright
        exact ⟨y, mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1, h2⟩, h3⟩⟩
      set x := M.min' hMne
      obtain ⟨hxM, hxS⟩ := mem_filter.mp (min'_mem M hMne)
      rw [mem_Ioo] at hxM
      have hbelow : ∀ y, u ≤ y → y < x → y ∈ S := by
        intro y h1 h2
        by_cases hyv : y ≤ v
        · exact hUV y h1 hyv
        · by_contra hyS
          have : y ∈ M := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hyS⟩
          have := min'_le M y this
          omega
      refine card_add_le_of_translate hBS x (x - v) hxS fun a ha hne => ⟨?_, ?_⟩
      · have := huA a ha; have := hvA a ha
        exact hbelow _ (by omega) (lt_of_le_of_ne (by omega) hne)
      · intro hb
        apply hxS
        have := hcl _ hb v hv a ha 0 le_rfl (by norm_num) (by omega) (by omega)
        convert this using 1; ring
    · push Not at hright
      have hx₀u : x₀ < u := by
        by_contra h; push Not at h
        by_cases hx₀v : x₀ ≤ v
        · exact hx₀S (hUV x₀ h hx₀v)
        · exact hx₀S (hright x₀ (by omega) hx₀N)
      set M := (Ico 0 u).filter (· ∉ S)
      have hMne : M.Nonempty := ⟨x₀, mem_filter.mpr ⟨mem_Ico.mpr ⟨hx₀0, hx₀u⟩, hx₀S⟩⟩
      set x := M.max' hMne
      obtain ⟨hxM, hxS⟩ := mem_filter.mp (max'_mem M hMne)
      rw [mem_Ico] at hxM
      have habove : ∀ y, x < y → y ≤ v → y ∈ S := by
        intro y h1 h2
        by_cases hyu : u ≤ y
        · exact hUV y hyu h2
        · by_contra hyS
          have : y ∈ M := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hyS⟩
          have := le_max' M y this
          omega
      refine card_add_le_of_translate hBS x (x - u) hxS fun a ha hne => ⟨?_, ?_⟩
      · have := huA a ha; have := hvA a ha
        exact habove _ (lt_of_le_of_ne (by omega) (Ne.symm hne)) (by omega)
      · intro hb
        apply hxS
        have := hcl _ hb u hu a ha 0 le_rfl (by norm_num) (by omega) (by omega)
        convert this using 1; ring

end Selector
