import Submission.Selector.PriceRow

/-!
# The 150-row certificate: constants, admissibility, links (E7/E8 definitions)

research/dft_path_review/shared.md (sections 1–3) and boost.md ("A chain of multipliers", "How
to verify a row"), with the shared constants of `check_shared.py`:

* `aPlus = 0.341787` replaces `.343` in tags `b`, `c`, `p`;
* the shift cases `0..7` cut at `0, 1/4, .2878, .294, 1/3, .3518, .43489, 1/2, (1+a_+)/2`;
* the `z` constants `B, C` and losses `L₀` (`check_shared.losses`, exact), and the `p2`
  matching losses `J`.

`checkCase` is the Bool check of one shift case (initial rows, links with threshold
elimination), and `checkCommon` the check of the three common rows. A row is checked against a
lower bound with `checkRow` (knots and left limits) and `rowOK` (admissibility of every term at
both ends of its `v`-range, total weight at most one). Multipliers are stored as integers in
units of `10⁻³` and link ratios in units of `10⁻²`, as in the export.
-/

namespace Selector

/-- `a_+ = 0.341787`. -/
def aPlus : ℚ := 341787 / 1000000

/-- `a_- = 0.341786`. -/
def aMinus : ℚ := 341786 / 1000000

/-- The `z` coefficient `B` of case `c`. -/
def zBc (c : ℕ) : ℚ :=
  match c with
  | 1 | 2 | 3 => 3 / 2
  | 4 => 1
  | 5 => 4
  | 7 => 3
  | _ => 0

/-- The `z` coefficient `C` of case `c`. -/
def zCc (c : ℕ) : ℚ :=
  match c with
  | 1 | 2 | 3 => 9 / 4
  | 4 => 2
  | 5 => 4
  | 7 => 3
  | _ => 0

/-- The `z` loss `L₀` of case `c`, sector `s` (`check_shared.losses`). -/
def zLc (c s : ℕ) : ℚ :=
  match c with
  | 1 => 91787 / 1000000
  | 2 => 53987 / 1000000
  | 3 => 47787 / 1000000
  | 4 => if s < 4 then 12681 / 500000 else 32707 / 500000
  | 5 => 5819 / 31250
  | 7 => 25361 / 1000000
  | _ => 0

/-- The `p2` matching loss `J` of case `c`. -/
def pJc (c : ℕ) : ℚ :=
  match c with
  | 1 => 189 / 1250
  | 2 => 22 / 125
  | 6 => 6511 / 50000
  | _ => 0

/-- The constants of case `c`, sector `s`. -/
def caseConsts (c s : ℕ) : CaseConsts where
  zB := zBc c
  zC := zCc c
  zL := zLc c s
  pJ := pJc c
  n2f := if c = 0 then 2 / 3 else 1 / 2
  aP := aPlus

/-- The lowest knot of sector `s`: prices are at least `max(0, 1/2 - (s+1)/8)`. -/
def secLo (s : ℕ) : ℕ := 72 - 18 * (s + 1)

/-- The highest knot of sector `s`: prices are at most `(s+1)/8`. -/
def secHi (s : ℕ) : ℕ := 18 * (s + 1)

namespace RT

/-- Admissibility of a term in case `cc`, sector `s`; `low` allows the link tags `b`, `c`. -/
def adm (cc s : ℕ) (low : Bool) : RT → Bool
  | g i j l w => decide (0 < w) && decide (1 ≤ i) && decide (i ≤ j) &&
      decide ((i : ℤ) - 1 ≤ j + l) && decide (2 * i + j ≤ 18 * s) &&
      decide ((2 * i + j : ℤ) + l - 2 ≤ 18 * s)
  | n i w => decide (0 < w) && decide (1 ≤ i) && decide (2 * i ≤ 72) && decide (s < 4)
  | n2 i w => decide (0 < w) && decide (1 ≤ i) && decide (2 * i ≤ 72) && decide (cc < 7)
  | p i w => decide (0 < w) && decide (1 ≤ i) && decide (2 * i ≤ 72) && decide (cc < 7)
  | p2 i w => decide (0 < w) && decide (1 ≤ i) && decide (2 * i ≤ 72) &&
      (cc == 1 || cc == 2 || cc == 6)
  | z i w => decide (0 < w) && decide (1 ≤ i) && decide (2 * i ≤ 72) &&
      (cc == 1 || cc == 2 || cc == 3 || cc == 4 || cc == 5 || cc == 7)
  | b i w => decide (0 < w) && decide (1 ≤ i) && decide (i ≤ 72) && low
  | c i w => decide (0 < w) && decide (2 ≤ i) && i % 2 == 0 && decide (i ≤ 72) && low

/-- Is this a growth term? -/
def isG : RT → Bool
  | g _ _ _ _ => true
  | _ => false

/-- The layer-`K` charges of a link term (boost.md (1)): `b` at `i` costs `F_K(i/72)`, `c` at `i`
costs `F_K(i/144) + F_K(i/72)`. Pairs `(j, u)` stand for `u F_K(j/72)`. -/
def charge : RT → List (ℕ × ℚ)
  | b i w => [(i, (w : ℚ) / 10 ^ 10)]
  | c i w => [(i / 2, (w : ℚ) / 10 ^ 10), (i, (w : ℚ) / 10 ^ 10)]
  | _ => []

end RT

/-- Admissibility of a whole row and total weight at most one. -/
def rowOK (c s : ℕ) (low : Bool) (row : List RT) : Bool :=
  row.all (RT.adm c s low) && decide ((row.map RT.w).sum ≤ 10 ^ 10)

/-- The extra indicators of a high row: `+ w_j F_r(j/72)`. -/
def highExtra (pairs : List (ℕ × ℕ)) : Inds :=
  pairs.map fun e => ((e.2 : ℚ) / 10 ^ 10, 2 * (e.1 : ℤ), 2 * (e.1 : ℤ))

/-- Total weight at index `j` of a list of pairs. -/
def weightAt (l : List (ℕ × ℚ)) (j : ℕ) : ℚ := ((l.filter fun e => e.1 == j).map Prod.snd).sum

/-- The excess `∑_j (u_j - ρ w_j)_+` of a low row (boost.md, "The checker proves
`∑_j (u_j - ρ w_j)_+ < 10⁻⁹`"); here it is computed exactly and paid in full. -/
def excess (row : List RT) (pairs : List (ℕ × ℕ)) (rho : ℚ) : ℚ :=
  let u := row.flatMap RT.charge
  let w := pairs.map fun e => (e.1, (e.2 : ℚ) / 10 ^ 10)
  ((List.range 73).map fun j => max 0 (weightAt u j - rho * weightAt w j)).sum

/-- One link: next multiplier (`10⁻³`), ratio `ρ` (`10⁻²`), the weights `(j, w_j)` of
`Z = ∑ w_j F_K(j/72)` (`10⁻¹⁰`), the high row with its certified value, and the low rows (in
increasing sector order) with their certified values. -/
structure LinkD where
  g : ℕ
  rho : ℕ
  pairs : List (ℕ × ℕ)
  high : List RT
  hval : ℚ
  lows : List (List RT)
  lvals : List ℚ

/-- One shift case: first multiplier, initial rows (sector 2 for cases `0..4`, then the low
sectors), and the links. -/
structure CaseD where
  g0 : ℕ
  start : List (List RT)
  links : List LinkD

/-- The low sectors that need linked rows. -/
def lowSectors (c : ℕ) : List ℕ := if c < 5 then [3, 4] else [4]

/-- Check one row at multiplier `γ` (`10⁻³`) in sector `s` against the value `R`. -/
def checkAt (tarOf : ℕ → List ℚ) (c s γ : ℕ) (low : Bool) (row : List RT) (extra : Inds)
    (R : ℚ) : Bool :=
  !(tarOf γ).isEmpty && rowOK c s low row &&
    checkRow (tarOf γ) (secLo s) (secHi s) (rowExpand (caseConsts c s) row extra) R

/-- One link from the current multiplier `γ`: the high row at `γ` (with the threshold terms
`+ w_j F_r(j/72)`), the low rows at the next multiplier, and the chain inequality
`(1 + ρ) R ≤ L - excess + ρ H` for each low row. -/
def linkOK (tarOf : ℕ → List ℚ) (c : ℕ) (R : ℚ) (γ : ℕ) (l : LinkD) : Bool :=
  decide (γ < l.g) && decide (0 < l.rho) &&
  l.pairs.all (fun e => decide (1 ≤ e.1) && decide (e.1 ≤ 72)) &&
  checkAt tarOf c 7 γ false l.high (highExtra l.pairs) l.hval &&
  l.lows.length == (lowSectors c).length && l.lvals.length == (lowSectors c).length &&
  ((lowSectors c).zip (l.lows.zip l.lvals)).all (fun e =>
    checkAt tarOf c e.1 l.g true e.2.1 [] e.2.2 &&
    decide ((1 + (l.rho : ℚ) / 100) * R ≤
      e.2.2 - excess e.2.1 l.pairs ((l.rho : ℚ) / 100) + (l.rho : ℚ) / 100 * l.hval))

/-- The links of a case, from the current multiplier `γ`. -/
def checkLinks (tarOf : ℕ → List ℚ) (c : ℕ) (R : ℚ) : ℕ → List LinkD → Bool
  | γ, [] => γ == 1764
  | γ, l :: ls => linkOK tarOf c R γ l && checkLinks tarOf c R l.g ls

theorem checkLinks_cons {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} {γ : ℕ} {l : LinkD}
    {ls : List LinkD} (h : linkOK tarOf c R γ l = true) (hs : checkLinks tarOf c R l.g ls = true) :
    checkLinks tarOf c R γ (l :: ls) = true := by
  simp [checkLinks, h, hs]

theorem checkLinks_nil {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} :
    checkLinks tarOf c R 1764 [] = true := rfl

/-- The initial rows of a case. Sector `2` (cases `0..4`) is checked at both multiplier
endpoints `1.653`, `1.764`; the low sectors at the first multiplier. -/
def startOK (tarOf : ℕ → List ℚ) (c : ℕ) (d : CaseD) (R : ℚ) : Bool :=
  decide (1653 ≤ d.g0) &&
  (if c < 5 then
    match d.start with
    | [r2, r3, r4] => checkAt tarOf c 2 1653 false r2 [] R && checkAt tarOf c 2 1764 false r2 [] R &&
        checkAt tarOf c 3 d.g0 false r3 [] R && checkAt tarOf c 4 d.g0 false r4 [] R
    | _ => false
  else
    match d.start with
    | [r4] => checkAt tarOf c 4 d.g0 false r4 [] R
    | _ => false)

/-- **One shift case**: the initial rows, then the links. -/
def checkCase (tarOf : ℕ → List ℚ) (c : ℕ) (d : CaseD) (R : ℚ) : Bool :=
  startOK tarOf c d R && checkLinks tarOf c R d.g0 d.links

theorem checkCase_of {tarOf : ℕ → List ℚ} {c : ℕ} {d : CaseD} {R : ℚ}
    (h1 : startOK tarOf c d R = true) (h2 : checkLinks tarOf c R d.g0 d.links = true) :
    checkCase tarOf c d R = true := by
  simp [checkCase, h1, h2]

/-- **The common rows**: sectors `5, 6` at both endpoints, sector `7` at `1.764` (only `g`
terms, so the case constants do not matter; case `5` and `0` as in `check_shared.py`). -/
def checkCommon (tarOf : ℕ → List ℚ) (r5 r6 r7 : List RT) (R : ℚ) : Bool :=
  r5.all RT.isG && r6.all RT.isG && r7.all RT.isG &&
  checkAt tarOf 5 5 1653 false r5 [] R && checkAt tarOf 5 5 1764 false r5 [] R &&
  checkAt tarOf 5 6 1653 false r6 [] R && checkAt tarOf 5 6 1764 false r6 [] R &&
  checkAt tarOf 0 7 1764 false r7 [] R

end Selector

namespace Selector

/-! ### Assembling the checks from one-row pieces

Each row check is a separate kernel computation; these lemmas put them together. -/

/-- The cheap part of a link check. -/
def linkBase (c γ : ℕ) (l : LinkD) : Bool :=
  decide (γ < l.g) && decide (0 < l.rho) &&
  l.pairs.all (fun e => decide (1 ≤ e.1) && decide (e.1 ≤ 72)) &&
  l.lows.length == (lowSectors c).length && l.lvals.length == (lowSectors c).length

/-- The chain inequality of a low row. -/
def chainIneq (R : ℚ) (l : LinkD) (row : List RT) (L : ℚ) : Bool :=
  decide ((1 + (l.rho : ℚ) / 100) * R ≤ L - excess row l.pairs ((l.rho : ℚ) / 100) + (l.rho : ℚ) / 100 * l.hval)

theorem linkOK_of_two {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} {γ : ℕ} {l : LinkD}
    {r3 r4 : List RT} {L3 L4 : ℚ} (hc : c < 5) (hlows : l.lows = [r3, r4])
    (hvals : l.lvals = [L3, L4]) (hb : linkBase c γ l = true)
    (hh : checkAt tarOf c 7 γ false l.high (highExtra l.pairs) l.hval = true)
    (h3 : checkAt tarOf c 3 l.g true r3 [] L3 = true) (h4 : checkAt tarOf c 4 l.g true r4 [] L4 = true)
    (i3 : chainIneq R l r3 L3 = true) (i4 : chainIneq R l r4 L4 = true) :
    linkOK tarOf c R γ l = true := by
  have hl : lowSectors c = [3, 4] := by simp [lowSectors, hc]
  unfold linkBase at hb
  unfold chainIneq at i3 i4
  simp only [linkOK, hl, hlows, hvals] at hb ⊢
  simp_all
  all_goals exact hb.2

theorem linkOK_of_one {tarOf : ℕ → List ℚ} {c : ℕ} {R : ℚ} {γ : ℕ} {l : LinkD}
    {r4 : List RT} {L4 : ℚ} (hc : 5 ≤ c) (hlows : l.lows = [r4])
    (hvals : l.lvals = [L4]) (hb : linkBase c γ l = true)
    (hh : checkAt tarOf c 7 γ false l.high (highExtra l.pairs) l.hval = true)
    (h4 : checkAt tarOf c 4 l.g true r4 [] L4 = true) (i4 : chainIneq R l r4 L4 = true) :
    linkOK tarOf c R γ l = true := by
  have hl : lowSectors c = [4] := by simp [lowSectors]; omega
  unfold linkBase at hb
  unfold chainIneq at i4
  simp only [linkOK, hl, hlows, hvals] at hb ⊢
  simp_all
  all_goals exact hb.2

theorem startOK_of_three {tarOf : ℕ → List ℚ} {c : ℕ} {d : CaseD} {R : ℚ} {r2 r3 r4 : List RT}
    (hc : c < 5) (hs : d.start = [r2, r3, r4]) (hg : 1653 ≤ d.g0)
    (a : checkAt tarOf c 2 1653 false r2 [] R = true) (b : checkAt tarOf c 2 1764 false r2 [] R = true)
    (h3 : checkAt tarOf c 3 d.g0 false r3 [] R = true) (h4 : checkAt tarOf c 4 d.g0 false r4 [] R = true) :
    startOK tarOf c d R = true := by
  simp [startOK, hc, hs, hg, a, b, h3, h4]

theorem startOK_of_one {tarOf : ℕ → List ℚ} {c : ℕ} {d : CaseD} {R : ℚ} {r4 : List RT}
    (hc : 5 ≤ c) (hs : d.start = [r4]) (hg : 1653 ≤ d.g0)
    (h4 : checkAt tarOf c 4 d.g0 false r4 [] R = true) :
    startOK tarOf c d R = true := by
  have : ¬ c < 5 := by omega
  simp [startOK, this, hs, hg, h4]

theorem checkCommon_of {tarOf : ℕ → List ℚ} {r5 r6 r7 : List RT} {R : ℚ}
    (g5 : r5.all RT.isG = true) (g6 : r6.all RT.isG = true) (g7 : r7.all RT.isG = true)
    (a : checkAt tarOf 5 5 1653 false r5 [] R = true) (b : checkAt tarOf 5 5 1764 false r5 [] R = true)
    (c' : checkAt tarOf 5 6 1653 false r6 [] R = true) (d : checkAt tarOf 5 6 1764 false r6 [] R = true)
    (e : checkAt tarOf 0 7 1764 false r7 [] R = true) :
    checkCommon tarOf r5 r6 r7 R = true := by
  simp [checkCommon, g5, g6, g7, a, b, c', d, e]

end Selector
