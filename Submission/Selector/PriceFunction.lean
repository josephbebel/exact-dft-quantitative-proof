import Submission.Selector.PriceDual

/-!
# Layer price functions on the real line

For site prices `c ≥ 0` and error price `λ ≥ 0`, entropy.md ("Dual problem and lattice") puts
\[ q_r(y) = \inf_{\text{lists allowed at layer } r} \Big(\sum m\,c_j + λ\,|y - \mathrm{value}|\Big),
   \qquad 0 \le r \le K, \]
where a list is allowed at layer `r` if each of its terms is double or sits at a site of layer
`> r` (layer `0` is the virtual layer permitting all single terms). Lists have unbounded length
here. This file proves the identities used by the price proof:

* `0 ≤ q_r`, `q_r(0) = 0`, `q_r(y) ≤ λ|y|`;
* `q_r` is even, subadditive and `λ`-Lipschitz;
* `q_r ≤ q_{r'}` for `r ≤ r'`;
* `q_{r'}(2y) ≤ 2 q_0(y)` for every `r'` (in particular `q_K(2y) ≤ 2 q_0(y)`, the direction of
  `q_K(2t) = 2q_0(t)` that the proof uses);
* `q_r(t_i) ≤ c_i` when site `i` lies in layer `r + 1` (entropy.md, eq. (2)).
-/

namespace Selector

open Finset

namespace SignedList

variable {s : ℕ}

@[simp] theorem use_nil (j : Fin s) : use ([] : SignedList s) j = 0 := rfl

@[simp] theorem use_cons (τ : Term s) (ℓ : SignedList s) (j : Fin s) :
    use (τ :: ℓ) j = (if τ.site = j then τ.mult else 0) + ℓ.use j := by
  simp [use]

@[simp] theorem use_append (ℓ ℓ' : SignedList s) (j : Fin s) :
    use (ℓ ++ ℓ') j = ℓ.use j + ℓ'.use j := by
  simp [use]

@[simp] theorem value_nil (t : Fin s → ℝ) : value t ([] : SignedList s) = 0 := rfl

@[simp] theorem value_cons (t : Fin s → ℝ) (τ : Term s) (ℓ : SignedList s) :
    value t (τ :: ℓ) = (τ.coeff : ℝ) * t τ.site + ℓ.value t := by
  simp [value]

@[simp] theorem value_append (t : Fin s → ℝ) (ℓ ℓ' : SignedList s) :
    value t (ℓ ++ ℓ') = ℓ.value t + ℓ'.value t := by
  simp [value]

/-- Flip every sign. -/
def negList (ℓ : SignedList s) : SignedList s := ℓ.map fun τ => { τ with neg := !τ.neg }

@[simp] theorem use_negList (ℓ : SignedList s) (j : Fin s) : (negList ℓ).use j = ℓ.use j := by
  induction ℓ with
  | nil => rfl
  | cons τ ℓ ih =>
    simp only [negList, List.map_cons] at ih ⊢
    rw [use_cons, use_cons, ih]
    rfl

@[simp] theorem value_negList (t : Fin s → ℝ) (ℓ : SignedList s) :
    (negList ℓ).value t = -ℓ.value t := by
  induction ℓ with
  | nil => simp [negList]
  | cons τ ℓ ih =>
    simp only [negList, List.map_cons] at ih ⊢
    rw [value_cons, value_cons, ih]
    obtain ⟨j, b, n⟩ := τ
    cases b <;> cases n <;> simp [Term.coeff, Term.mult] <;> ring

/-- Replace each single term by the corresponding double term and each double term by two
copies of itself. -/
def dblList : SignedList s → SignedList s
  | [] => []
  | τ :: ℓ => (if τ.double then [τ, τ] else [{ τ with double := true }]) ++ dblList ℓ

@[simp] theorem use_dblList (ℓ : SignedList s) (j : Fin s) :
    (dblList ℓ).use j = 2 * ℓ.use j := by
  induction ℓ with
  | nil => rfl
  | cons τ ℓ ih =>
    rw [dblList, use_append, ih, use_cons]
    obtain ⟨k, b, n⟩ := τ
    cases b <;> by_cases h : k = j <;> simp [h, Term.mult] <;> ring

@[simp] theorem value_dblList (t : Fin s → ℝ) (ℓ : SignedList s) :
    (dblList ℓ).value t = 2 * ℓ.value t := by
  induction ℓ with
  | nil => simp [dblList]
  | cons τ ℓ ih =>
    rw [dblList, value_append, ih, value_cons]
    obtain ⟨k, b, n⟩ := τ
    cases b <;> cases n <;> simp [Term.coeff, Term.mult] <;> ring

theorem double_of_mem_dblList {ℓ : SignedList s} {τ : Term s} (h : τ ∈ dblList ℓ) :
    τ.double = true := by
  induction ℓ with
  | nil => simp [dblList] at h
  | cons σ ℓ ih =>
    rw [dblList, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; rw [h]; exact hd
      · simp only [List.mem_singleton] at h; rw [h]
    · exact ih h

end SignedList

open SignedList

/-- A list is allowed at layer `r` if each term is double or sits in a layer `> r`. -/
def LayerAllowed {s : ℕ} (layer : Fin s → ℕ) (r : ℕ) (ℓ : SignedList s) : Prop :=
  ∀ τ ∈ ℓ, τ.double = true ∨ r < layer τ.site

theorem allowed_iff_layerAllowed {s : ℕ} (layer : Fin s → ℕ) (i : Fin s) (ℓ : SignedList s) :
    ℓ.Allowed layer i ↔ LayerAllowed layer (layer i) ℓ := Iff.rfl

/-- The layer price `q_r(y)`: the infimum of `listCost` over all lists allowed at layer `r`. -/
noncomputable def layerPrice {s : ℕ} (layer : Fin s → ℕ) (t c : Fin s → ℝ) (lam : ℝ) (r : ℕ)
    (y : ℝ) : ℝ :=
  ⨅ ℓ : {ℓ : SignedList s // LayerAllowed layer r ℓ}, listCost t c lam y ℓ.1

section Price

variable {s : ℕ} (layer : Fin s → ℕ) (t c : Fin s → ℝ) (lam : ℝ)
variable {c lam}

theorem listCost_nonneg (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (y : ℝ) (ℓ : SignedList s) :
    0 ≤ listCost t c lam y ℓ := by
  unfold listCost
  have : 0 ≤ ∑ j, c j * (ℓ.use j : ℝ) := Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by simp)
  have : 0 ≤ lam * |y - ℓ.value t| := mul_nonneg hlam (abs_nonneg _)
  linarith

theorem listCost_nil (y : ℝ) : listCost t c lam y [] = lam * |y| := by
  simp [listCost]

theorem layerAllowed_nil (r : ℕ) : LayerAllowed layer r ([] : SignedList s) := by
  simp [LayerAllowed]

theorem layerPrice_le (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) {r : ℕ} (y : ℝ) {ℓ : SignedList s}
    (hℓ : LayerAllowed layer r ℓ) : layerPrice layer t c lam r y ≤ listCost t c lam y ℓ :=
  ciInf_le (f := fun ℓ : {ℓ : SignedList s // LayerAllowed layer r ℓ} => listCost t c lam y ℓ.1)
    ⟨0, Set.forall_mem_range.mpr fun ℓ' => listCost_nonneg t hc hlam y ℓ'.1⟩ ⟨ℓ, hℓ⟩

theorem le_layerPrice {r : ℕ} {y b : ℝ}
    (h : ∀ ℓ : SignedList s, LayerAllowed layer r ℓ → b ≤ listCost t c lam y ℓ) :
    b ≤ layerPrice layer t c lam r y := by
  have : Nonempty {ℓ : SignedList s // LayerAllowed layer r ℓ} := ⟨⟨[], layerAllowed_nil layer r⟩⟩
  exact le_ciInf fun ℓ => h ℓ.1 ℓ.2

theorem layerPrice_nonneg (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y : ℝ) :
    0 ≤ layerPrice layer t c lam r y :=
  le_layerPrice layer t fun ℓ _ => listCost_nonneg t hc hlam y ℓ

theorem layerPrice_le_abs (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y : ℝ) :
    layerPrice layer t c lam r y ≤ lam * |y| := by
  rw [← listCost_nil t y]
  exact layerPrice_le layer t hc hlam y (layerAllowed_nil layer r)

theorem layerPrice_zero (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) :
    layerPrice layer t c lam r 0 = 0 :=
  le_antisymm (by simpa using layerPrice_le_abs layer t hc hlam r 0)
    (layerPrice_nonneg layer t hc hlam r 0)

theorem layerPrice_neg_le (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y : ℝ) :
    layerPrice layer t c lam r (-y) ≤ layerPrice layer t c lam r y := by
  refine le_layerPrice layer t fun ℓ hℓ => ?_
  have hn : LayerAllowed layer r (negList ℓ) := by
    intro τ hτ
    simp only [negList, List.mem_map] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    exact hℓ σ hσ
  refine (layerPrice_le layer t hc hlam (-y) hn).trans (le_of_eq ?_)
  simp only [listCost, use_negList, value_negList]
  rw [show -y - -ℓ.value t = -(y - ℓ.value t) by ring, abs_neg]

/-- `q_r` is even. -/
theorem layerPrice_neg (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y : ℝ) :
    layerPrice layer t c lam r (-y) = layerPrice layer t c lam r y :=
  le_antisymm (layerPrice_neg_le layer t hc hlam r y)
    (by simpa using layerPrice_neg_le layer t hc hlam r (-y))

/-- `q_r` is subadditive. -/
theorem layerPrice_add_le (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y z : ℝ) :
    layerPrice layer t c lam r (y + z) ≤
      layerPrice layer t c lam r y + layerPrice layer t c lam r z := by
  have key : ∀ ℓ₁ ℓ₂, LayerAllowed layer r ℓ₁ → LayerAllowed layer r ℓ₂ →
      layerPrice layer t c lam r (y + z) ≤ listCost t c lam y ℓ₁ + listCost t c lam z ℓ₂ := by
    intro ℓ₁ ℓ₂ h₁ h₂
    have h : LayerAllowed layer r (ℓ₁ ++ ℓ₂) := by
      intro τ hτ
      rcases List.mem_append.mp hτ with hτ | hτ
      · exact h₁ τ hτ
      · exact h₂ τ hτ
    refine (layerPrice_le layer t hc hlam (y + z) h).trans ?_
    simp only [listCost, use_append, value_append, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    have : |y + z - (ℓ₁.value t + ℓ₂.value t)| ≤ |y - ℓ₁.value t| + |z - ℓ₂.value t| := by
      rw [show y + z - (ℓ₁.value t + ℓ₂.value t) = (y - ℓ₁.value t) + (z - ℓ₂.value t) by ring]
      exact abs_add_le _ _
    nlinarith
  have step : ∀ ℓ₂, LayerAllowed layer r ℓ₂ →
      layerPrice layer t c lam r (y + z) - listCost t c lam z ℓ₂ ≤
        layerPrice layer t c lam r y := by
    intro ℓ₂ h₂
    refine le_layerPrice layer t fun ℓ₁ h₁ => ?_
    have := key ℓ₁ ℓ₂ h₁ h₂
    linarith
  have : layerPrice layer t c lam r (y + z) - layerPrice layer t c lam r y ≤
      layerPrice layer t c lam r z := by
    refine le_layerPrice layer t fun ℓ₂ h₂ => ?_
    have := step ℓ₂ h₂
    linarith
  linarith

theorem layerPrice_le_add_lip (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y z : ℝ) :
    layerPrice layer t c lam r y ≤ layerPrice layer t c lam r z + lam * |y - z| := by
  have : layerPrice layer t c lam r y - lam * |y - z| ≤ layerPrice layer t c lam r z := by
    refine le_layerPrice layer t fun ℓ hℓ => ?_
    have h1 := layerPrice_le layer t hc hlam y hℓ
    have h2 : |y - ℓ.value t| ≤ |z - ℓ.value t| + |y - z| := by
      rw [show y - ℓ.value t = (z - ℓ.value t) + (y - z) by ring]; exact abs_add_le _ _
    simp only [listCost] at h1 ⊢
    nlinarith
  linarith

/-- `q_r` is `λ`-Lipschitz. -/
theorem layerPrice_lipschitz (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r : ℕ) (y z : ℝ) :
    |layerPrice layer t c lam r y - layerPrice layer t c lam r z| ≤ lam * |y - z| := by
  rw [abs_le]
  have h1 := layerPrice_le_add_lip layer t hc hlam r y z
  have h2 := layerPrice_le_add_lip layer t hc hlam r z y
  rw [abs_sub_comm] at h2
  constructor <;> linarith

/-- `q_r` is nondecreasing in the layer. -/
theorem layerPrice_mono (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) {r r' : ℕ} (hr : r ≤ r') (y : ℝ) :
    layerPrice layer t c lam r y ≤ layerPrice layer t c lam r' y :=
  le_layerPrice layer t fun _ hℓ => layerPrice_le layer t hc hlam y fun τ hτ =>
    (hℓ τ hτ).imp_right fun h => lt_of_le_of_lt hr h

/-- Doubling: `q_{r'}(2y) ≤ 2 q_0(y)` for every layer `r'`. -/
theorem layerPrice_two_mul_le (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) (r' : ℕ) (y : ℝ) :
    layerPrice layer t c lam r' (2 * y) ≤ 2 * layerPrice layer t c lam 0 y := by
  have : layerPrice layer t c lam r' (2 * y) / 2 ≤ layerPrice layer t c lam 0 y := by
    refine le_layerPrice layer t fun ℓ _ => ?_
    have hd : LayerAllowed layer r' (dblList ℓ) := fun τ hτ => Or.inl (double_of_mem_dblList hτ)
    have := layerPrice_le layer t hc hlam (2 * y) hd
    have e : listCost t c lam (2 * y) (dblList ℓ) = 2 * listCost t c lam y ℓ := by
      simp only [listCost, use_dblList, value_dblList, Nat.cast_mul, Nat.cast_ofNat]
      rw [show 2 * y - 2 * ℓ.value t = 2 * (y - ℓ.value t) by ring, abs_mul, abs_two, mul_add,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    linarith
  linarith

/-- The single term `+t_i` bounds the price of the previous layer: `q_r(t_i) ≤ c_i` when
`i` lies in layer `r + 1` (or any later layer). -/
theorem layerPrice_site_le (hc : ∀ j, 0 ≤ c j) (hlam : 0 ≤ lam) {r : ℕ} (i : Fin s)
    (hi : r < layer i) : layerPrice layer t c lam r (t i) ≤ c i := by
  have h : LayerAllowed layer r [⟨i, false, false⟩] := by
    intro τ hτ
    simp only [List.mem_singleton] at hτ
    subst hτ
    exact Or.inr hi
  refine (layerPrice_le layer t hc hlam (t i) h).trans (le_of_eq ?_)
  simp [listCost, Term.coeff, Term.mult]

end Price

end Selector
