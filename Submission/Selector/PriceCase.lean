import Submission.Selector.PriceLink

/-!
# One shift case: the chain of multipliers (E8)

boost.md, "A chain of multipliers": for a checked case (`checkCase`) and checked common rows
(`checkCommon`) there is a multiplier `γ ∈ [1.653, 1.764]` of the chain such that every layer
`r` (each in its own price sector `sec r`) satisfies `N R - 2 ≤ ∑_X (e_k + (1-2k/n) Q_r/γ)`.
The threshold test of a link is `N (R - H) ≤ ∑_j w_j N F_K(j/72)`; on a pass the high row
works at the current multiplier, on a failure the low rows work at the next one, because
`(1 + ρ) R ≤ L - excess + ρ H` (checked exactly). Sectors `2, 5, 6` are checked at both ends of
`[1.653, 1.764]` and hold in between by affinity in `1/γ`.
-/

namespace Selector

open Finset

/-- The layer sum at multiplier `γ`. -/
noncomputable def layerSum (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (n : ℕ) (k : ℤ → ℕ) (γ : ℝ) : ℝ :=
  ∑ X ∈ Ico α (α + N), (orderEntropy n (k X) + (1 - 2 * (k X : ℝ) / n) * (Q ((X : ℝ) / N) / γ))

/-- `∑_j w_j F(j/72)` in counts. -/
noncomputable def zCnt (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (pairs : List (ℕ × ℕ)) : ℝ :=
  (pairs.map fun e => ((e.2 : ℝ) / 10 ^ 10) * cntR N α Q ((e.1 : ℝ) / 72)).sum

/-- Everything known about one layer. -/
structure LayerFacts (N : ℕ) (α τ : ℤ) (Q QK : ℝ → ℝ) (c s : ℕ) : Prop extends
    LayerHyp N α τ Q QK c s where
  hrange : ∀ X ∈ Ico α (α + N),
    (secLo s : ℝ) ≤ 144 * Q ((X : ℝ) / N) ∧ 144 * Q ((X : ℝ) / N) ≤ secHi s
  hFK : ∀ y, cntR N α QK y ≤ cntR N α Q y
  hs2 : 2 ≤ s
  hs7 : s ≤ 7
  hs5 : 5 ≤ c → 4 ≤ s
  hc : c ≤ 7

theorem checkAt_sound {tarOf : ℕ → List ℚ}
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) {c s γ : ℕ} {low : Bool}
    {row : List RT} {extra : Inds} {R : ℚ} (hs : s ≤ 7)
    (h : checkAt tarOf c s γ low row extra R = true) :
    rowOK c s low row = true ∧
      SiteBound ((γ : ℝ) / 1000) (secLo s) (secHi s) (rowExpand (caseConsts c s) row extra) R := by
  unfold checkAt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨hne, hok⟩, hrow⟩ := h
  rcases htc γ with he | ht
  · exact absurd he hne
  · refine ⟨hok, ?_⟩
    have := siteBound_of_check ht (by unfold secHi; omega) hrow
    simpa using this

theorem layer_plain {N : ℕ} {α τ : ℤ} {Q QK : ℝ → ℝ} {c s : ℕ} (h : LayerFacts N α τ Q QK c s)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ → ℕ) (hk : ∀ X, k X ≤ n) {γ : ℝ} {low : Bool} {row : List RT}
    {R : ℝ} (hok : rowOK c s low row = true)
    (hsite : SiteBound γ (secLo s) (secHi s) (rowExpand (caseConsts c s) row []) R) :
    N * R - 2 - rowCharge N α QK row ≤ layerSum N α Q n k γ := by
  have hl := rowLoss_le hok
  have := row_mean hsite hn k hk h.hrange (M := -2 - rowCharge N α QK row) (fun v hv => by
    have := row_ge h.toLayerHyp h.hc hok [] hv.1 hv.2
    simp only [cntSum, List.map_nil, List.sum_nil, add_zero] at this
    linarith)
  unfold layerSum; linarith

theorem layer_high {N : ℕ} {α τ : ℤ} {Q QK : ℝ → ℝ} {c s : ℕ} (h : LayerFacts N α τ Q QK c s)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ → ℕ) (hk : ∀ X, k X ≤ n) {γ : ℝ} {row : List RT}
    {pairs : List (ℕ × ℕ)} {R : ℝ} (hok : rowOK c s false row = true)
    (hsite : SiteBound γ (secLo s) (secHi s) (rowExpand (caseConsts c s) row (highExtra pairs)) R) :
    N * R - 2 + zCnt N α Q pairs ≤ layerSum N α Q n k γ := by
  have hl := rowLoss_le hok
  have hc0 := rowCharge_eq_zero (N := N) (α := α) (QK := QK) hok
  have := row_mean hsite hn k hk h.hrange (M := -2 + zCnt N α Q pairs) (fun v hv => by
    have := row_ge h.toLayerHyp h.hc hok (highExtra pairs) hv.1 hv.2
    rw [cntSum_highExtra] at this
    unfold zCnt
    linarith)
  unfold layerSum; linarith

theorem zCnt_mono {N : ℕ} {α : ℤ} {Q QK : ℝ → ℝ} (hF : ∀ y, cntR N α QK y ≤ cntR N α Q y)
    (pairs : List (ℕ × ℕ)) : zCnt N α QK pairs ≤ zCnt N α Q pairs := by
  induction pairs with
  | nil => simp [zCnt]
  | cons e l ih =>
    simp only [zCnt, List.map_cons, List.sum_cons] at ih ⊢
    have := hF ((e.1 : ℝ) / 72)
    have hw : (0 : ℝ) ≤ (e.2 : ℝ) / 10 ^ 10 := by positivity
    nlinarith

/-! ### Rows of `g` terms do not depend on the case -/

theorem expand_isG {t : RT} (ht : t.isG = true) (k k' : CaseConsts) : t.expand k = t.expand k' := by
  cases t <;> simp_all [RT.isG, RT.expand]

theorem rowExpand_isG {row : List RT} (h : row.all RT.isG = true) (k k' : CaseConsts)
    (extra : Inds) : rowExpand k row extra = rowExpand k' row extra := by
  induction row with
  | nil => rfl
  | cons t row ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [rowExpand, List.foldr_cons] at ih ⊢
    rw [expand_isG h.1 k k', ih h.2]

theorem rowOK_isG {row : List RT} (h : row.all RT.isG = true) {c c' s : ℕ} {low : Bool}
    (hok : rowOK c s low row = true) : rowOK c' s low row = true := by
  unfold rowOK at hok ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hok h ⊢
  refine ⟨fun t ht => ?_, hok.2⟩
  have h1 := hok.1 t ht
  have h2 := h t ht
  cases t <;> simp_all [RT.isG, RT.adm]

/-! ### The chain -/

theorem checkLinks_le {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} :
    ∀ (ls : List LinkD) (γ : ℕ), checkLinks tarOf c R γ ls = true → γ ≤ 1764
  | [], γ, h => by simp [checkLinks] at h; omega
  | l :: ls, γ, h => by
    simp only [checkLinks, Bool.and_eq_true] at h
    have := checkLinks_le ls l.g h.2
    unfold linkOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- The data of one case on all layers `1 ≤ r ≤ K`. -/
structure CaseSetting (N : ℕ) (α τ : ℤ) (QK : ℝ → ℝ) (Qs : ℕ → ℝ → ℝ) (sec : ℕ → ℕ) (c K : ℕ) :
    Prop where
  facts : ∀ r, 1 ≤ r → r ≤ K → LayerFacts N α τ (Qs r) QK c (sec r)

/-- A multiplier is good for a set of layers. -/
def GoodFor (N : ℕ) (α : ℤ) (Qs : ℕ → ℝ → ℝ) (K n : ℕ) (R : ℝ) (S : ℕ → Prop) (γ : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ K → S r → ∀ k : ℤ → ℕ, (∀ X, k X ≤ n) →
    N * R - 2 ≤ layerSum N α (Qs r) n k ((γ : ℝ) / 1000)

theorem lowSectors_cases (c : ℕ) : (c < 5 ∧ lowSectors c = [3, 4]) ∨ (5 ≤ c ∧ lowSectors c = [4]) := by
  unfold lowSectors
  by_cases h : c < 5
  · left; simp [h]
  · right; simp [h]; omega

/-- The low rows of a checked link. -/
theorem linkOK_low {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} {γ : ℕ} {l : LinkD}
    (h : linkOK tarOf c R γ l = true) {s : ℕ} (hs : s ∈ lowSectors c) :
    ∃ row L, checkAt tarOf c s l.g true row [] L = true ∧
      (1 + (l.rho : ℚ) / 100) * R ≤ L - excess row l.pairs ((l.rho : ℚ) / 100) +
        (l.rho : ℚ) / 100 * l.hval := by
  unfold linkOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hlen1⟩, hlen2⟩, hall⟩ := h
  have key : ∀ e ∈ (lowSectors c).zip (l.lows.zip l.lvals), e.1 = s →
      ∃ row L, checkAt tarOf c s l.g true row [] L = true ∧
        (1 + (l.rho : ℚ) / 100) * R ≤ L - excess row l.pairs ((l.rho : ℚ) / 100) +
          (l.rho : ℚ) / 100 * l.hval := by
    intro e he hes
    have := hall e he
    exact ⟨e.2.1, e.2.2, hes ▸ this.1, this.2⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hz : i < ((lowSectors c).zip (l.lows.zip l.lvals)).length := by
    simp only [List.length_zip, hlen1, hlen2, min_self]; exact hi
  exact key _ (List.getElem_mem hz) (by simp [List.getElem_zip])

/-- The high row of a checked link and its admissible pairs. -/
theorem linkOK_high {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} {γ : ℕ} {l : LinkD}
    (h : linkOK tarOf c R γ l = true) :
    γ < l.g ∧ 0 < l.rho ∧ (∀ e ∈ l.pairs, e.1 ≤ 72) ∧
      checkAt tarOf c 7 γ false l.high (highExtra l.pairs) l.hval = true := by
  unfold linkOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := h
  exact ⟨h1, h2, fun e he => (h3 e he).2, h4⟩

section Chain

variable {N : ℕ} {α τ : ℤ} {QK : ℝ → ℝ} {Qs : ℕ → ℝ → ℝ} {sec : ℕ → ℕ} {c K n : ℕ}
  {tarOf : ℕ → List ℚ}

/-- **The chain**: from the low layers good at `γ` and the checked links from `γ`, some
multiplier of the chain is good for low and high layers at once. -/
theorem chain (hset : CaseSetting N α τ QK Qs sec c K) (hn : 1 ≤ n)
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) {R : ℚ}
    (h7 : ∀ γ, γ = 1764 → GoodFor N α Qs K n R (fun r => sec r = 7) γ) :
    ∀ (ls : List LinkD) (γ : ℕ), 1653 ≤ γ → checkLinks tarOf c R γ ls = true →
      GoodFor N α Qs K n R (fun r => sec r ∈ lowSectors c) γ →
      ∃ γ', 1653 ≤ γ' ∧ γ' ≤ 1764 ∧ GoodFor N α Qs K n R (fun r => sec r ∈ lowSectors c) γ' ∧
        GoodFor N α Qs K n R (fun r => sec r = 7) γ'
  | [], γ, hγ, hc, hlow => by
    simp only [checkLinks, beq_iff_eq] at hc
    exact ⟨γ, hγ, hc.le, hlow, h7 γ hc⟩
  | l :: ls, γ, hγ, hc, hlow => by
    have hle := checkLinks_le (l :: ls) γ hc
    simp only [checkLinks, Bool.and_eq_true] at hc
    obtain ⟨hl, hls⟩ := hc
    obtain ⟨hlt, hρ, hp, hhigh⟩ := linkOK_high hl
    by_cases test : (N : ℝ) * (R - l.hval) ≤ zCnt N α QK l.pairs
    · -- pass: the high row works at `γ`
      refine ⟨γ, hγ, hle, hlow, fun r hr1 hr2 hr7 k hk => ?_⟩
      have hf := hset.facts r hr1 hr2
      rw [hr7] at hf
      obtain ⟨hok, hsite⟩ := checkAt_sound htc le_rfl hhigh
      have := layer_high hf hn k hk hok hsite
      have := zCnt_mono hf.hFK l.pairs
      nlinarith
    · -- failure: the low rows work at the next multiplier
      push Not at test
      apply chain hset hn htc h7 ls l.g (by omega) hls
      intro r hr1 hr2 hrs k hk
      have hf := hset.facts r hr1 hr2
      obtain ⟨row, L, hchk, hineq⟩ := linkOK_low hl hrs
      obtain ⟨hok, hsite⟩ := checkAt_sound htc hf.hs7 hchk
      have h1 := layer_plain hf hn k hk hok hsite
      have h2 := rowCharge_le (N := N) (α := α) (QK := QK) hok l.pairs hp
        (ρ := (l.rho : ℚ) / 100) (by positivity)
      have h3 : (1 + ((l.rho : ℚ) / 100 : ℝ)) * R ≤
          L - excess row l.pairs ((l.rho : ℚ) / 100) + ((l.rho : ℚ) / 100 : ℝ) * l.hval := by
        exact_mod_cast hineq
      have hρr : (0 : ℝ) ≤ ((l.rho : ℚ) / 100 : ℚ) := by positivity
      have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      unfold zCnt at test
      push_cast at h1 h2 h3 hρr ⊢
      nlinarith

/-- A checked plain row at multiplier `γ` makes `γ` good for the layers of its sector. -/
theorem good_of_site (hset : CaseSetting N α τ QK Qs sec c K) (hn : 1 ≤ n) {s : ℕ}
    {row : List RT} {R : ℚ} {γ : ℕ} (hok : rowOK c s false row = true)
    (hsite : SiteBound ((γ : ℝ) / 1000) (secLo s) (secHi s) (rowExpand (caseConsts c s) row []) R) :
    GoodFor N α Qs K n R (fun r => sec r = s) γ := by
  intro r hr1 hr2 hrs k hk
  have hf := hset.facts r hr1 hr2
  rw [hrs] at hf
  have := layer_plain hf hn k hk hok hsite
  rw [rowCharge_eq_zero hok] at this
  linarith

/-- A row checked at both ends `1.653`, `1.764` is good at every multiplier in between. -/
theorem good_of_two (hset : CaseSetting N α τ QK Qs sec c K) (hn : 1 ≤ n)
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) {s c' : ℕ} (hs : s ≤ 7)
    {row : List RT} {R : ℚ} (hG : row.all RT.isG = true ∨ c' = c)
    (h0 : checkAt tarOf c' s 1653 false row [] R = true)
    (h1 : checkAt tarOf c' s 1764 false row [] R = true) {γ : ℕ} (hγ0 : 1653 ≤ γ)
    (hγ1 : γ ≤ 1764) : GoodFor N α Qs K n R (fun r => sec r = s) γ := by
  obtain ⟨hok, hA⟩ := checkAt_sound htc hs h0
  obtain ⟨-, hB⟩ := checkAt_sound htc hs h1
  have hok' : rowOK c s false row = true := by
    rcases hG with hG | rfl
    · exact rowOK_isG hG hok
    · exact hok
  have he : rowExpand (caseConsts c' s) row [] = rowExpand (caseConsts c s) row [] := by
    rcases hG with hG | rfl
    · exact rowExpand_isG hG _ _ _
    · rfl
  rw [he] at hA hB
  apply good_of_site hset hn hok'
  have g0 : ((1653 : ℕ) : ℝ) / 1000 ≤ (γ : ℝ) / 1000 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); exact_mod_cast hγ0
  have g1 : (γ : ℝ) / 1000 ≤ ((1764 : ℕ) : ℝ) / 1000 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); exact_mod_cast hγ1
  exact siteBound_of_two (by norm_num) g0 g1 hA hB

theorem good_of_at (hset : CaseSetting N α τ QK Qs sec c K) (hn : 1 ≤ n)
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) {s : ℕ} (hs : s ≤ 7)
    {row : List RT} {R : ℚ} {γ : ℕ} (h : checkAt tarOf c s γ false row [] R = true) :
    GoodFor N α Qs K n R (fun r => sec r = s) γ := by
  obtain ⟨hok, hA⟩ := checkAt_sound htc hs h
  exact good_of_site hset hn hok hA

/-- **One shift case** (E8): a checked case and checked common rows give a multiplier
`γ ∈ [1653, 1764]` (units `10⁻³`) good for every layer. -/
theorem case_good (hset : CaseSetting N α τ QK Qs sec c K) (hn : 1 ≤ n)
    (htc : ∀ g, tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g)) {d : CaseD} {R : ℚ}
    (hcase : checkCase tarOf c d R = true) {r5 r6 r7 : List RT}
    (hcom : checkCommon tarOf r5 r6 r7 R = true) :
    ∃ γ : ℕ, 1653 ≤ γ ∧ γ ≤ 1764 ∧ GoodFor N α Qs K n R (fun _ => True) γ := by
  unfold checkCommon at hcom
  simp only [Bool.and_eq_true] at hcom
  obtain ⟨⟨⟨⟨⟨⟨⟨g5, g6⟩, g7⟩, c51⟩, c52⟩, c61⟩, c62⟩, c7⟩ := hcom
  unfold checkCase at hcase
  simp only [Bool.and_eq_true] at hcase
  obtain ⟨hstart, hlinks⟩ := hcase
  unfold startOK at hstart
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstart
  obtain ⟨hg0, hrest⟩ := hstart
  have hg0' := checkLinks_le d.links d.g0 hlinks
  -- sector 7 at the last multiplier
  have h7 : ∀ γ, γ = 1764 → GoodFor N α Qs K n R (fun r => sec r = 7) γ := by
    rintro γ rfl
    obtain ⟨hok, hA⟩ := checkAt_sound htc le_rfl c7
    rw [rowExpand_isG g7 _ (caseConsts c 7)] at hA
    exact good_of_site hset hn (rowOK_isG g7 hok) hA
  -- the sector-2 row (cases `0..4`) and the low rows at the first multiplier
  have hstart2 : (c < 5 → ∃ r2, checkAt tarOf c 2 1653 false r2 [] R = true ∧
      checkAt tarOf c 2 1764 false r2 [] R = true) ∧
      GoodFor N α Qs K n R (fun r => sec r ∈ lowSectors c) d.g0 := by
    by_cases hc5 : c < 5
    · rw [if_pos hc5] at hrest
      split at hrest
      · rename_i r2 r3 r4 _
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hrest
        refine ⟨fun _ => ⟨r2, a1, a2⟩, ?_⟩
        intro r hr1 hr2 hrs
        rcases lowSectors_cases c with ⟨-, hl⟩ | ⟨h5, -⟩
        · rw [hl] at hrs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
          rcases hrs with hrs | hrs
          · exact good_of_at hset hn htc (by norm_num) a3 r hr1 hr2 hrs
          · exact good_of_at hset hn htc (by norm_num) a4 r hr1 hr2 hrs
        · omega
      · exact absurd hrest (by simp)
    · rw [if_neg hc5] at hrest
      split at hrest
      · rename_i r4 _
        refine ⟨fun h => absurd h hc5, ?_⟩
        intro r hr1 hr2 hrs
        rcases lowSectors_cases c with ⟨h5, -⟩ | ⟨-, hl⟩
        · omega
        · rw [hl] at hrs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
          exact good_of_at hset hn htc (by norm_num) hrest r hr1 hr2 hrs
      · exact absurd hrest (by simp)
  obtain ⟨hs2, hlow0⟩ := hstart2
  obtain ⟨γ, hγ0, hγ1, hlow, hhigh⟩ := chain hset hn htc h7 d.links d.g0 hg0 hlinks hlow0
  refine ⟨γ, hγ0, hγ1, fun r hr1 hr2 _ => ?_⟩
  have hf := hset.facts r hr1 hr2
  have hs2' := hf.hs2
  have hs7 := hf.hs7
  have hs5 := hf.hs5
  by_cases e7 : sec r = 7
  · exact hhigh r hr1 hr2 e7
  by_cases el : sec r ∈ lowSectors c
  · exact hlow r hr1 hr2 el
  by_cases e5 : sec r = 5
  · exact good_of_two hset hn htc (by norm_num) (Or.inl g5) c51 c52 hγ0 hγ1 r hr1 hr2 e5
  by_cases e6 : sec r = 6
  · exact good_of_two hset hn htc (by norm_num) (Or.inl g6) c61 c62 hγ0 hγ1 r hr1 hr2 e6
  have e2 : sec r = 2 ∧ c < 5 := by
    rcases lowSectors_cases c with ⟨hc, hl⟩ | ⟨hc, hl⟩
    · rw [hl] at el; simp at el; omega
    · rw [hl] at el; simp at el; have := hs5 hc; omega
  obtain ⟨r2, a1, a2⟩ := hs2 e2.2
  exact good_of_two hset hn htc (by norm_num) (Or.inr rfl) a1 a2 hγ0 hγ1 r hr1 hr2 e2.1

end Chain

end Selector
