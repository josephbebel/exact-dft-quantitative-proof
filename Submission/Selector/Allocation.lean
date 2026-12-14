import Mathlib

/-!
# The finite allocation consumed by the selector rank lemma

This file only contains *statements* (definitions and `Prop`s). It formalizes the conclusion
of the section "Statement" of `research/integer_path_review/entropy.md` (branch
`codex/dft-path-optimization-20261213`), in the form consumed by the rank argument of
`research/integer_path_review/interpolation.md`.

## The paper statement

Retained sites `i < d'` carry a layer `r(i) ∈ {1,…,K}` and a reference weight `t_i` on the grid
`G = {a + j/N}`. For an order vector `k` put `x_i = k_i / n`. At every retained site use demand
`x_i` and available (helper) capacity `1 - x_i`. Each unit of demand at site `i` can use a
signed list of terms `± m t_j`:

* a double term (`m = 2`) can use any retained site `j` (including `i` itself);
* a single term (`m = 1`) requires a retained site `j` in a strictly later layer, `r(i) < r(j)`;
* the empty list is available.

A term consumes `m` units at site `j`; a list with signed sum `y` incurs error `|t_i - y|`.
The demands are split *fractionally* among these lists, respecting every helper capacity, with
total error at most `δ d` (summed over retained sites; `d` is the total number of blocks).

## Modelling choices (all deliberate, see also the docstrings below)

1. **Sites.** Retained sites are `Fin d'`. The set-aside sites (fewer than `2K`) do not appear
   in the fractional statement at all; the rank argument gives them bare differences.
2. **Terms.** A term is a structure `(site, double, neg)`; multiplicity `m = 2` iff `double`,
   sign `-` iff `neg`. A signed list is a `List (Term d')`, so repeated sites and repeated
   terms are allowed, exactly as in the paper (the dual argument removes zero-sum sublists only
   as a *proof device*).
3. **Real coefficients.** The weights `θ i ℓ` are real (the paper obtains them by separation).
   The data `t, x, δ` are also real; in the application they are rational.
4. **Finite menus.** The splitting at site `i` is a finitely supported function
   `θ i : SignedList d' →₀ ℝ`. In addition every list in the support has length at most
   `maxLen`. The paper's proof delivers `maxLen = 8N` ("lists of length at most `8N` suffice");
   the rounding step (`RoundingStatement`) needs *some* bound independent of `n`, because it
   loses one bare step per list in the support.
5. **Demand is an equality** `∑_ℓ θ i ℓ = x_i` (the empty list absorbs any slack).
6. **Capacity.** For each retained site `j`, the total helper use
   `∑_i ∑_ℓ θ i ℓ · use_j(ℓ)` is at most `1 - x_j`, where `use_j(ℓ)` is the sum of the
   multiplicities `m` of the terms of `ℓ` at site `j` (counted *with multiplicity and without
   sign*, as in "even repeated indices are charged in absolute value").
7. **Error** `∑_i ∑_ℓ θ i ℓ · |t_i - y(ℓ)| ≤ budget`, with `budget = δ d` in the application.
8. **Layers** are an arbitrary function `Fin d' → ℕ`; only the strict comparison for single
   terms is used. The concrete layout `i = jK + r - 1` is `gridLayer`/`gridWeight` below.

The rank argument needs an *integral* version (`IntAllocation`): `n`-scaled, with a list of
`|k|` concrete steps. The passage fractional → integral is `RoundingStatement`, a separate
lemma, proved in `Rounding.lean` (scale by `n`, floor each list multiplicity, give the unused demand bare
steps, handle set-aside sites by bare steps).
-/

namespace Selector

open Finset

/-! ### Terms and signed lists -/

/-- A term `± m t_j` of a signed list: `site = j`, `double` iff `m = 2`, `neg` iff the sign is
`-`. -/
structure Term (s : ℕ) where
  /-- The helper site `j`. -/
  site : Fin s
  /-- `m = 2` if `true`, `m = 1` if `false`. -/
  double : Bool
  /-- The sign is `-` if `true`. -/
  neg : Bool
  deriving DecidableEq

namespace Term

variable {s : ℕ}

/-- The multiplicity `m ∈ {1, 2}` of a term (number of units it consumes at its site). -/
def mult (τ : Term s) : ℕ := if τ.double then 2 else 1

/-- The signed multiplicity `± m`. -/
def coeff (τ : Term s) : ℤ := if τ.neg then -(τ.mult : ℤ) else (τ.mult : ℤ)

/-- A term may be used by the primary site `i` if it is double, or if it is single and its
site lies in a strictly later layer. -/
def Allowed (layer : Fin s → ℕ) (i : Fin s) (τ : Term s) : Prop :=
  τ.double = true ∨ layer i < layer τ.site

end Term

/-- A signed list of terms. -/
abbrev SignedList (s : ℕ) := List (Term s)

namespace SignedList

variable {s : ℕ}

/-- The signed sum `y = ∑ ± m t_j` of a list, for site weights `t`. -/
def value (t : Fin s → ℝ) (ℓ : SignedList s) : ℝ :=
  (ℓ.map fun τ => (τ.coeff : ℝ) * t τ.site).sum

/-- The number of units the list consumes at site `j`: the sum of the multiplicities `m` of its
terms at `j` (no signs, repetitions counted). -/
def use (ℓ : SignedList s) (j : Fin s) : ℕ :=
  (ℓ.map fun τ => if τ.site = j then τ.mult else 0).sum

/-- Every term of the list is allowed for the primary site `i`. -/
def Allowed (layer : Fin s → ℕ) (i : Fin s) (ℓ : SignedList s) : Prop :=
  ∀ τ ∈ ℓ, τ.Allowed layer i

end SignedList

/-! ### The fractional allocation (conclusion of entropy.md, "Statement") -/

/-- A fractional allocation on `d'` retained sites with layers `layer`, reference weights `t`,
demands `x`, total error budget `budget` (`= δ d`) and list length bound `maxLen` (`= 8N`).
`θ i ℓ` is the amount of the demand of site `i` served by the list `ℓ`. -/
structure FracAllocation (d' : ℕ) (layer : Fin d' → ℕ) (t x : Fin d' → ℝ) (budget : ℝ)
    (maxLen : ℕ) where
  /-- The fractional splitting of the demand of each site among signed lists. -/
  θ : Fin d' → SignedList d' →₀ ℝ
  nonneg : ∀ i ℓ, 0 ≤ θ i ℓ
  /-- Single terms only at strictly later layers (double terms anywhere). -/
  allowed : ∀ i, ∀ ℓ ∈ (θ i).support, ℓ.Allowed layer i
  /-- Finite menus: all lists used are short. -/
  short : ∀ i, ∀ ℓ ∈ (θ i).support, ℓ.length ≤ maxLen
  /-- The demand `x_i` is split exactly. -/
  demand : ∀ i, (θ i).sum (fun _ c => c) = x i
  /-- Helper capacity `1 - x_j` at every retained site. -/
  capacity : ∀ j, ∑ i, (θ i).sum (fun ℓ c => c * (ℓ.use j : ℝ)) ≤ 1 - x j
  /-- Total error. -/
  error : ∑ i, (θ i).sum (fun ℓ c => c * |t i - ℓ.value t|) ≤ budget

/-- **The allocation hypothesis** (conclusion of entropy.md, section "Statement"): a fractional
allocation exists. -/
def AllocationHyp (d' : ℕ) (layer : Fin d' → ℕ) (t x : Fin d' → ℝ) (budget : ℝ)
    (maxLen : ℕ) : Prop :=
  Nonempty (FracAllocation d' layer t x budget maxLen)

/-! ### The concrete layout of entropy.md -/

/-- `N = 2 ⌊d / (2K)⌋`, the grid size per layer. -/
def gridSize (K d : ℕ) : ℕ := 2 * (d / (2 * K))

/-- `d' = K N`, the number of retained sites. -/
def retained (K d : ℕ) : ℕ := K * gridSize K d

theorem retained_le (K d : ℕ) : retained K d ≤ d := by
  unfold retained gridSize
  calc K * (2 * (d / (2 * K))) = (2 * K) * (d / (2 * K)) := by ring
    _ ≤ d := Nat.mul_div_le d (2 * K)

/-- Site `i = jK + r - 1` (`1 ≤ r ≤ K`, `0 ≤ j < N`) lies in layer `r = i % K + 1`. -/
def gridLayer (K : ℕ) (s : ℕ) (i : Fin s) : ℕ := i.val % K + 1

/-- Site `i = jK + r - 1` has reference weight `t_i = a + j/N` with `j = i / K`. -/
noncomputable def gridWeight (K N : ℕ) (a : ℝ) (s : ℕ) (i : Fin s) : ℝ :=
  a + ((i.val / K : ℕ) : ℝ) / N

/-- `a = 2 ⌊N a_* / 2⌋ / N` (entropy.md). -/
noncomputable def gridStart (N : ℕ) (aStar : ℝ) : ℝ :=
  (2 * ⌊(N : ℝ) * aStar / 2⌋ : ℝ) / N

/-- The masses `2^h C(n,h)` (`= 3^n π(h)`), `0 ≤ h ≤ n`, sorted in decreasing order. Ties are
irrelevant for the values. -/
def massSorted (n : ℕ) : List ℕ :=
  ((List.range (n + 1)).map fun h => 2 ^ h * n.choose h).mergeSort (fun a b => decide (b ≤ a))

/-- `e_k = -ln(π_k)/n` where `π_k` is the mass at (zero-based) index `k` in decreasing order. -/
noncomputable def orderEntropy (n k : ℕ) : ℝ :=
  -Real.log (((massSorted n).getD k 0 : ℝ) / 3 ^ n) / n

/-- **The complete statement of entropy.md, section "Statement"**, with its constants as
parameters (`K = 10^7`, `D = 10^32 + 1`, `a_* = 0.346513136060`, cutoff `0.1206796`,
`δ = 10^{-10}` in entropy.md): for every `D ≤ d ≤ 3D`, every block length `n ≥ 1` and every
order vector `k` with `∑ e_{k_i} ≤ cutoff · d · ln 2`, the fractional allocation exists on the
`d' = KN` retained sites, with layers `i % K + 1`, reference weights `a + ⌊i/K⌋/N`, demands
`k_i / n`, error budget `δ d` and lists of length `≤ 8N`.

(The DFT variant `research/dft_path_review/boost.md` uses the same `AllocationHyp` with
`K = 10^10`, `D = 10^35 + 1`, cutoff `0.125722193` and a start `a` defined from the physical
weights; it is obtained by replacing `gridStart N aStar` with that value.) -/
def EntropyStatement (K D : ℕ) (aStar cutoff δ : ℝ) : Prop :=
  ∀ d n : ℕ, D ≤ d → d ≤ 3 * D → 1 ≤ n → ∀ k : Fin d → ℕ, (∀ i, k i ≤ n) →
    ∑ i, orderEntropy n (k i) ≤ cutoff * d * Real.log 2 →
    AllocationHyp (retained K d) (gridLayer K _)
      (gridWeight K (gridSize K d) (gridStart (gridSize K d) aStar) _)
      (fun i => (k (Fin.castLE (retained_le K d) i) : ℝ) / n)
      (δ * d) (8 * gridSize K d)

/-- The constants of entropy.md. -/
def EntropyStatementIntegerPath : Prop :=
  EntropyStatement (10 ^ 7) (10 ^ 32 + 1) 0.346513136060 0.1206796 (1 / 10 ^ 10)

/-! ### The integral allocation consumed by the rank lemma -/

/-- **Integral allocation** for the order vector `k` on all `d` sites (block length `n`,
physical weights `w`): a list of `M` steps; step `s` has a primary site `primary s` and a
signed list `list s`, and stands for the integer direction
`e_{primary s} - ∑_{τ ∈ list s} (± m_τ) e_{site τ}` (`stepVec`).

* exactly `k_i` steps have primary site `i`;
* single terms only at strictly later layers;
* coordinate use: `k_j + ∑_s use_j(list s) ≤ n`;
* total weighted discrepancy `∑_s |w_{primary s} - y_w(list s)| ≤ budget`.

This is what the "Band and capacity" paragraph of entropy.md produces from a fractional
allocation (see `RoundingStatement`). -/
structure IntAllocation (d n : ℕ) (layer : Fin d → ℕ) (w : Fin d → ℝ) (k : Fin d → ℕ)
    (budget : ℝ) where
  /-- Number of steps (`= ∑ k_i`). -/
  M : ℕ
  primary : Fin M → Fin d
  list : Fin M → SignedList d
  count : ∀ i, (univ.filter fun s => primary s = i).card = k i
  allowed : ∀ s, (list s).Allowed layer (primary s)
  capacity : ∀ j, k j + ∑ s, (list s).use j ≤ n
  discrepancy : ∑ s, |w (primary s) - (list s).value w| ≤ budget

/-- The integer direction of a step with primary site `i` and list `ℓ`. -/
def stepVec {d : ℕ} (i : Fin d) (ℓ : SignedList d) : Fin d → ℤ :=
  fun j => (if j = i then 1 else 0) - (ℓ.map fun τ => if τ.site = j then τ.coeff else 0).sum

/-! ### The rounding step (proved in `Submission/Selector/Rounding.lean` as `roundingStatement`) -/

/-- **Rounding (fractional → integral)**, entropy.md "Band and capacity", stated with an
explicit budget. Let `k : Fin d → ℕ` with `k_i ≤ n`. Suppose the fractional allocation exists on
the first `d' ≤ d` sites with demands `k_i/n` (and error budget `E`), and the physical weights
`w` satisfy `|w_i - W t_i| ≤ η` on retained sites, with `W ≥ 0` and `|w_i| ≤ 1` everywhere.
Then the integral allocation exists on all `d` sites (layers extended arbitrarily, here by `0`
on set-aside sites, which only receive bare steps) with budget
`n W E + η d' n + (∑_{retained i} #supp θ_i) + n (d - d')`; the third term is bounded by
`d' · #(lists of length ≤ maxLen)`, independent of `n`.

To keep the statement independent of `θ`, the support term is replaced by the crude bound
`d' * (4 d' + 1) ^ maxLen` (`4 d'` terms per position, lists of length `≤ maxLen`). -/
def RoundingStatement : Prop :=
  ∀ (d d' n : ℕ) (hd : d' ≤ d) (layer : Fin d' → ℕ) (t : Fin d' → ℝ) (w : Fin d → ℝ)
    (k : Fin d → ℕ) (E W η : ℝ) (maxLen : ℕ),
    (∀ i, k i ≤ n) → 0 ≤ W → (∀ i, |w i| ≤ 1) →
    (∀ i : Fin d', |w (Fin.castLE hd i) - W * t i| ≤ η) →
    AllocationHyp d' layer t (fun i => (k (Fin.castLE hd i) : ℝ) / n) E maxLen →
    Nonempty (IntAllocation d n
      (fun j => if h : j.val < d' then layer ⟨j.val, h⟩ else 0) w k
      (n * W * E + η * d' * n + d' * (4 * d' + 1) ^ maxLen + n * (d - d')))

end Selector
