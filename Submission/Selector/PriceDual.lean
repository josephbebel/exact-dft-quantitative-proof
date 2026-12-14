import Submission.Selector.Allocation

/-!
# Separation: a failed fractional allocation yields prices

This is the first step of the section "Dual problem and lattice" of
`research/integer_path_review/entropy.md` (branch `codex/dft-path-optimization-20261213`):
if no fractional allocation (`AllocationHyp`) exists on the finite menu of lists of length
`≤ L`, then there are nonnegative site prices `c_j` and an error price `λ` with
\[ \sum_i x_i\, q_i > \sum_j (1 - x_j) c_j + λ E, \]
where `q_i` is the cheapest cost `∑_j c_j use_j(ℓ) + λ |t_i - y(ℓ)|` of an allowed list `ℓ`
of length `≤ L` at site `i` (entropy.md, eq. (1), before passing to unrestricted lists).

We state the conclusion for every selection of allowed short lists, which is equivalent
because `x ≥ 0`, and keep a strict margin `m`.

## Proof

The feasible splittings `Θ` (nonnegative, demand `x_i` split exactly, zero off allowed lists)
form a compact convex subset of a finite-dimensional space. Their image under the linear map
"helper loads and total error" is compact and convex, and misses the closed convex lower set
`{v ≤ (1 - x, E)}` (otherwise the allocation exists). The Hahn–Banach separation theorem
`geometric_hahn_banach_compact_closed` gives a functional `f`. Since the lower set is
unbounded below in every coordinate, `f` has nonpositive coefficients; `c, λ` are their
negatives. This avoids closedness of finitely generated cones (Minkowski–Weyl), which is not
available in Mathlib.
-/

namespace Selector

open Finset

instance Term.finite (s : ℕ) : Finite (Term s) :=
  Finite.of_injective (fun τ : Term s => (τ.site, τ.double, τ.neg)) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

/-- The cost `∑_j c_j use_j(ℓ) + λ |y - value_t(ℓ)|` of the list `ℓ` for the target `y`, with
site weights `t`, site prices `c` and error price `lam`. -/
noncomputable def listCost {s : ℕ} (t c : Fin s → ℝ) (lam y : ℝ) (ℓ : SignedList s) : ℝ :=
  ∑ j, c j * (ℓ.use j : ℝ) + lam * |y - ℓ.value t|

/-- All signed lists of length at most `L` (the finite menu). -/
noncomputable def menuLists (s L : ℕ) : Finset (SignedList s) :=
  (List.finite_length_le (Term s) L).toFinset

@[simp] theorem mem_menuLists {s L : ℕ} {ℓ : SignedList s} :
    ℓ ∈ menuLists s L ↔ ℓ.length ≤ L := by
  simp [menuLists]

section Separation

variable {d' : ℕ} (layer : Fin d' → ℕ) (t x : Fin d' → ℝ) (budget : ℝ) (L : ℕ)

/-- Index type of the menu. -/
local notation "Menu" => {ℓ // ℓ ∈ menuLists d' L}

/-- Coefficient of `θ i ℓ` in coordinate `o` of the image: helper use at `some j`, error at
`none`. -/
noncomputable def sepCoef (o : Option (Fin d')) (i : Fin d') (ℓ : SignedList d') : ℝ :=
  match o with
  | none => |t i - ℓ.value t|
  | some j => (ℓ.use j : ℝ)

/-- The linear map `θ ↦ (helper loads, total error)`. -/
noncomputable def sepMap : (Fin d' → Menu → ℝ) →ₗ[ℝ] (Option (Fin d') → ℝ) where
  toFun θ o := ∑ i, ∑ ℓ, θ i ℓ * sepCoef t o i ℓ.1
  map_add' θ θ' := by
    funext o
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a θ := by
    funext o
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The feasible splittings. -/
def sepTheta : Set (Fin d' → Menu → ℝ) :=
  {θ | (∀ i ℓ, 0 ≤ θ i ℓ) ∧ (∀ i, ∑ ℓ, θ i ℓ = x i) ∧
    (∀ i ℓ, ¬ (ℓ.1 : SignedList d').Allowed layer i → θ i ℓ = 0)}

theorem sepTheta_convex : Convex ℝ (sepTheta layer x L) := by
  rintro θ ⟨h0, h1, h2⟩ θ' ⟨h0', h1', h2'⟩ a b ha hb hab
  refine ⟨fun i ℓ => ?_, fun i => ?_, fun i ℓ hℓ => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h0 i ℓ; have := h0' i ℓ; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, h1']
    rw [← add_mul, hab, one_mul]
  · simp [h2 i ℓ hℓ, h2' i ℓ hℓ]

theorem sepTheta_isCompact : IsCompact (sepTheta layer x L) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : sepTheta layer x L =
        (⋂ i, ⋂ ℓ, {θ | 0 ≤ θ i ℓ}) ∩ (⋂ i, {θ | ∑ ℓ, θ i ℓ = x i}) ∩
          ⋂ i, ⋂ ℓ, {θ | ¬ (ℓ.1 : SignedList d').Allowed layer i → θ i ℓ = 0} := by
      ext θ; simp [sepTheta, and_assoc]
    rw [e]
    refine ((isClosed_iInter fun i => isClosed_iInter fun ℓ => ?_).inter
      (isClosed_iInter fun i => ?_)).inter (isClosed_iInter fun i => isClosed_iInter fun ℓ => ?_)
    · exact isClosed_le continuous_const ((continuous_apply ℓ).comp (continuous_apply i))
    · exact isClosed_eq (continuous_finsetSum _ fun ℓ _ =>
        (continuous_apply ℓ).comp (continuous_apply i)) continuous_const
    · by_cases h : (ℓ.1 : SignedList d').Allowed layer i
      · simp [h]
      · simp only [h, not_false_eq_true, forall_const]
        exact isClosed_eq ((continuous_apply ℓ).comp (continuous_apply i)) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨∑ i, |x i|, fun θ ⟨h0, h1, _⟩ => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ℓ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 i ℓ)]
    calc θ i ℓ ≤ ∑ ℓ', θ i ℓ' :=
          Finset.single_le_sum (fun ℓ' _ => h0 i ℓ') (Finset.mem_univ ℓ)
      _ = x i := h1 i
      _ ≤ |x i| := le_abs_self _
      _ ≤ ∑ i', |x i'| :=
          Finset.single_le_sum (f := fun i' => |x i'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)

/-- The finitely supported splitting built from `θ`. -/
noncomputable def sepFinsupp (θ : Fin d' → Menu → ℝ) (i : Fin d') : SignedList d' →₀ ℝ :=
  Finsupp.onFinset (menuLists d' L)
    (fun ℓ => if h : ℓ ∈ menuLists d' L then θ i ⟨ℓ, h⟩ else 0)
    (fun ℓ hℓ => by by_contra h; exact hℓ (dif_neg h))

theorem sepFinsupp_apply (θ : Fin d' → Menu → ℝ) (i : Fin d') (ℓ : SignedList d') :
    sepFinsupp L θ i ℓ = if h : ℓ ∈ menuLists d' L then θ i ⟨ℓ, h⟩ else 0 := rfl

theorem sepFinsupp_sum (θ : Fin d' → Menu → ℝ) (i : Fin d') (g : SignedList d' → ℝ → ℝ)
    (hg : ∀ ℓ, g ℓ 0 = 0) : (sepFinsupp L θ i).sum g = ∑ ℓ : Menu, g ℓ.1 (θ i ℓ) := by
  rw [sepFinsupp, Finsupp.onFinset_sum _ hg, ← Finset.sum_attach, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [dif_pos ℓ.2]

/-- **Separation on finite menus** (entropy.md, eq. (1) for the finite menu). -/
theorem exists_prices_of_not_allocationHyp (hx : ∀ i, 0 ≤ x i)
    (h : ¬ AllocationHyp d' layer t x budget L) :
    ∃ (c : Fin d' → ℝ) (lam m : ℝ), (∀ j, 0 ≤ c j) ∧ 0 ≤ lam ∧
      ∑ j, (1 - x j) * c j + lam * budget < m ∧
      ∀ sel : Fin d' → SignedList d', (∀ i, (sel i).Allowed layer i) →
        (∀ i, (sel i).length ≤ L) → m ≤ ∑ i, x i * listCost t c lam (t i) (sel i) := by
  classical
  set Θ := sepTheta layer x L
  set A := sepMap (d' := d') t L
  set b : Option (Fin d') → ℝ := fun o => match o with
    | none => budget
    | some j => 1 - x j with hb
  have hA : Continuous A := LinearMap.continuous_of_finiteDimensional A
  have hS1 : Convex ℝ (A '' Θ) := (sepTheta_convex layer x L).linear_image A
  have hS2 : IsCompact (A '' Θ) := (sepTheta_isCompact layer x L).image hA
  -- the image misses the lower set below `b`
  have disj : Disjoint (A '' Θ) (Set.Iic b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ, ⟨h0, h1, h2⟩, rfl⟩ hle
    apply h
    refine ⟨⟨sepFinsupp L θ, fun i ℓ => ?_, fun i ℓ hℓ => ?_, fun i ℓ hℓ => ?_, fun i => ?_,
      fun j => ?_, ?_⟩⟩
    · rw [sepFinsupp_apply]; split_ifs <;> simp [h0]
    · rw [Finsupp.mem_support_iff, sepFinsupp_apply] at hℓ
      split_ifs at hℓ with hm
      · by_contra hna; exact hℓ (h2 i ⟨ℓ, hm⟩ hna)
      · exact absurd rfl hℓ
    · rw [Finsupp.mem_support_iff, sepFinsupp_apply] at hℓ
      split_ifs at hℓ with hm
      · exact mem_menuLists.mp hm
      · exact absurd rfl hℓ
    · rw [sepFinsupp_sum L θ i (fun _ c => c) (fun _ => rfl)]; exact h1 i
    · have := hle (some j)
      simp only [A, sepMap, LinearMap.coe_mk, AddHom.coe_mk, sepCoef, hb] at this
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
      exact sepFinsupp_sum L θ i (fun ℓ c => c * (ℓ.use j : ℝ)) (fun _ => zero_mul _)
    · have := hle none
      simp only [A, sepMap, LinearMap.coe_mk, AddHom.coe_mk, sepCoef, hb] at this
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
      exact sepFinsupp_sum L θ i (fun ℓ c => c * |t i - ℓ.value t|) (fun _ => zero_mul _)
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hS1 hS2 (convex_Iic b) isClosed_Iic disj
  -- coordinates of `f`
  set e : Option (Fin d') → ℝ := fun o => f (fun o' => if o = o' then 1 else 0) with he
  have hf : ∀ w, f w = ∑ o, w o * e o := by
    intro w
    have := LinearMap.pi_apply_eq_sum_univ (f : (Option (Fin d') → ℝ) →ₗ[ℝ] ℝ) w
    simpa [smul_eq_mul] using this
  -- `f` has nonpositive coefficients
  have he0 : ∀ o, e o ≤ 0 := by
    intro o
    by_contra hpos
    push Not at hpos
    set M := (f b - v) / e o + 1
    have hM : 0 ≤ M := by
      have : v < f b := hfv b (Set.mem_Iic.mpr le_rfl)
      have : 0 ≤ (f b - v) / e o := div_nonneg (by linarith) hpos.le
      linarith
    have hmem : (b - M • fun o' => if o = o' then (1 : ℝ) else 0) ∈ Set.Iic b := by
      intro o'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have : 0 ≤ M * (if o = o' then (1 : ℝ) else 0) := by split_ifs <;> simp [hM]
      linarith
    have := hfv _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at this
    have hcalc : M * e o = f b - v + e o := by
      simp only [M]; field_simp
    have : f b - M * e o < f b - v := by rw [hcalc]; linarith
    linarith
  refine ⟨fun j => -e (some j), -e none, -u, fun j => by linarith [he0 (some j)],
    by linarith [he0 none], ?_, ?_⟩
  · have := hfv b (Set.mem_Iic.mpr le_rfl)
    rw [hf] at this
    simp only [Fintype.sum_option, hb] at this
    have e1 : ∑ j, (1 - x j) * -e (some j) + -e none * budget =
        -(budget * e none + ∑ j, (1 - x j) * e (some j)) := by
      simp only [mul_neg, Finset.sum_neg_distrib]; ring
    rw [e1]; linarith
  · intro sel hsel hlen
    let θ : Fin d' → Menu → ℝ := fun i ℓ => if ℓ.1 = sel i then x i else 0
    have hθ : θ ∈ Θ := by
      refine ⟨fun i ℓ => ?_, fun i => ?_, fun i ℓ hℓ => ?_⟩
      · simp only [θ]; split_ifs <;> simp [hx]
      · have hm : sel i ∈ menuLists d' L := mem_menuLists.mpr (hlen i)
        rw [Finset.sum_eq_single ⟨sel i, hm⟩]
        · simp [θ]
        · intro ℓ _ hne
          simp only [θ]
          rw [if_neg]
          intro h'; exact hne (Subtype.ext h')
        · simp
      · simp only [θ]
        rw [if_neg]
        rintro h'; rw [h'] at hℓ; exact hℓ (hsel i)
    have := hfu _ ⟨θ, hθ, rfl⟩
    rw [hf] at this
    have hAθ : ∀ o, A θ o = ∑ i, x i * sepCoef t o i (sel i) := by
      intro o
      simp only [A, sepMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : sel i ∈ menuLists d' L := mem_menuLists.mpr (hlen i)
      rw [Finset.sum_eq_single ⟨sel i, hm⟩]
      · simp [θ]
      · intro ℓ _ hne
        simp only [θ]
        rw [if_neg, zero_mul]
        intro h'; exact hne (Subtype.ext h')
      · simp
    simp only [hAθ, Fintype.sum_option, sepCoef] at this
    have e2 : ∑ i, x i * listCost t (fun j => -e (some j)) (-e none) (t i) (sel i) =
        -((∑ i, x i * |t i - (sel i).value t|) * e none +
          ∑ j, (∑ i, x i * ((sel i).use j : ℝ)) * e (some j)) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j i => x i * ((sel i).use j : ℝ) * e (some j)),
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [listCost, mul_add, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]; linarith

end Separation

end Selector
