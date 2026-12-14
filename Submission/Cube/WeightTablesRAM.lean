import Submission.Cube.WeightElimRAM
import Submission.Cube.SurvivorWord
import Submission.Selector.BoxIndex

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The weight solve on the machine: the selector system and its solved table

Phase B, step B6b-3 (`notes/dft-phaseB-design.md`, "Status B6b", plan items 1–3). The machine
form of `Selector.Solve.solvedWeight` on the box `[0,n]^d`, indexed by box position
(`Selector.BoxIndex`: position `c` holds the type `dig n d c`, digits of `c` in base `n+1`):

* rows: the positions whose `massOrd` type is heavy (`rowL`, a filter of `range ((n+1)^d)`;
  `cutRows_eq`); columns: the positions passing a band test `B` (`colL`, `colsB_eq`);
* entries: `entry n d r c = ∏_{i<d} kt n (massOrd n (digit r i)) (digit c i)` with the single
  Krawtchouk table `kt n h u = krawPos − krawNeg` (`entry_eq`: the cast of `typeEntry`);
* `sysC`, `rhsC`: the system and the right side `−∑_{c} x₀(c)·entry(r, c)` over the whole box;
  `yC`: elimination on the Gram table; `FC c = ∑_r entry(r, c)·y_r` (`Mᵀy` at box position `c`);
* `outC c = x₀ + (F c − F (N−1−c))/2` on the band, `x₀` off it.

**`outC_eq`**: `outC c` is the complex cast of
`solvedWeight n (massOrd n) (cutRows θn θd n) ((boxList d n).filter B) x₀ (dig n d c)`
(`solve_map` for `ℚ → ℂ`, `dig_compl` for the complement). -/

namespace Cube.WeightTables
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Selector Selector.Solve Selector.BoxIndex Cube.WeightElim

noncomputable section

/-! ## Box positions -/

/-- The type at box position `c`. -/
def dig (n d c : ℕ) : Fin d → ℕ := fun i => digit n d c i

theorem dig_le (n d c : ℕ) (i : Fin d) : dig n d c i ≤ n := by
  unfold dig digit; exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))

theorem dig_zero (n d : ℕ) : dig n d 0 = 0 := by
  funext i; simp [dig, digit]

theorem getD_map_dig (n d : ℕ) (L : List ℕ) (r : ℕ) :
    (L.map (dig n d)).getD r 0 = dig n d (L.getD r 0) := by
  rw [← dig_zero n d, List.getD_map]

theorem boxList_eq_map (n d : ℕ) : boxList d n = (List.range ((n + 1) ^ d)).map (dig n d) := by
  apply List.ext_getElem
  · simp [boxList_length]
  · intro c h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hc : c < (n + 1) ^ d := by rwa [boxList_length] at h1
    have := getD_boxList n d c hc
    rw [List.getD_eq_getElem _ _ h1] at this
    exact this

theorem typeIdx_dig (n d c : ℕ) (hc : c < (n + 1) ^ d) : typeIdx n (dig n d c) = c := by
  have h1 := getD_typeIdx n (dig n d c) (dig_le n d c)
  have h2 := getD_boxList n d c hc
  have hlt := typeIdx_lt n (dig n d c) (dig_le n d c)
  rw [List.getD_eq_getElem _ _ (by rw [boxList_length]; exact hlt)] at h1
  rw [List.getD_eq_getElem _ _ (by rw [boxList_length]; exact hc)] at h2
  exact ((boxList_nodup d n).getElem_inj_iff).1 (h1.trans h2.symm)

theorem typeIdx_add_compl (n : ℕ) : ∀ {d : ℕ} (u : Fin d → ℕ), (∀ i, u i ≤ n) →
    typeIdx n u + typeIdx n (compl n u) + 1 = (n + 1) ^ d
  | 0, _, _ => by simp [typeIdx]
  | d + 1, u, hu => by
    have ih := typeIdx_add_compl n (Fin.tail u) fun i => hu _
    have htail : Fin.tail (compl n u) = compl n (Fin.tail u) := rfl
    have h0 := hu 0
    have hc0 : compl n u 0 = n - u 0 := rfl
    have e2 : u 0 + (n - u 0) = n := by omega
    simp only [typeIdx]
    rw [htail, hc0, pow_succ]
    calc u 0 * (n + 1) ^ d + typeIdx n (Fin.tail u) +
          ((n - u 0) * (n + 1) ^ d + typeIdx n (compl n (Fin.tail u))) + 1
        = (u 0 + (n - u 0)) * (n + 1) ^ d +
          (typeIdx n (Fin.tail u) + typeIdx n (compl n (Fin.tail u)) + 1) := by ring
      _ = (n + 1) ^ d * (n + 1) := by rw [e2, ih]; ring

/-- **Complements of box positions**: the complement type sits at `N − 1 − c`. -/
theorem dig_compl (n d c : ℕ) (hc : c < (n + 1) ^ d) :
    compl n (dig n d c) = dig n d ((n + 1) ^ d - 1 - c) := by
  have hb : ∀ i, compl n (dig n d c) i ≤ n := fun i => Nat.sub_le _ _
  have hs := typeIdx_add_compl n (dig n d c) (dig_le n d c)
  rw [typeIdx_dig n d c hc] at hs
  have hi : typeIdx n (compl n (dig n d c)) = (n + 1) ^ d - 1 - c := by omega
  have h1 := getD_typeIdx n (compl n (dig n d c)) hb
  rw [hi, getD_boxList n d _ (by omega)] at h1
  exact h1.symm

theorem dig_mem_boxList (n d c : ℕ) : dig n d c ∈ boxList d n :=
  mem_boxList.2 (dig_le n d c)

/-! ## Rows, columns, entries -/

/-- The row test at box position `c`: the `massOrd` type is heavy. -/
def rowP (θn θd n d : ℕ) (c : ℕ) : Bool :=
  decide (SurvivorTest.Heavy θn θd n (fun i : Fin d => massOrd n (dig n d c i)))

/-- The row positions. -/
def rowL (θn θd n d : ℕ) : List ℕ := (List.range ((n + 1) ^ d)).filter (rowP θn θd n d)

/-- The column positions of a band test `B`. -/
def colL (n d : ℕ) (B : (Fin d → ℕ) → Bool) : List ℕ :=
  (List.range ((n + 1) ^ d)).filter fun c => B (dig n d c)

theorem cutRows_eq (θn θd n d : ℕ) :
    cutRows (d := d) θn θd n = (rowL θn θd n d).map (dig n d) := by
  unfold cutRows rowL; rw [boxList_eq_map, List.filter_map]; rfl

theorem colsB_eq (n d : ℕ) (B : (Fin d → ℕ) → Bool) :
    (boxList d n).filter B = (colL n d B).map (dig n d) := by
  unfold colL; rw [boxList_eq_map, List.filter_map]; rfl

/-- The Krawtchouk table entry. -/
def kt (n h u : ℕ) : ℂ := (krawPos n h u : ℂ) - (krawNeg n h u : ℂ)

/-- The system entry at row position `r` (order vector) and box position `c`. -/
def entry (n d r c : ℕ) : ℂ := ∏ i ∈ range d, kt n (massOrd n (digit n d r i)) (digit n d c i)

theorem entry_eq (n d r c : ℕ) :
    entry n d r c = ((typeEntry n (fun i : Fin d => massOrd n (dig n d r i)) (dig n d c) : ℤ) : ℂ) := by
  rw [typeEntry_eq]
  push_cast
  unfold entry kt dig
  exact (Fin.prod_univ_eq_prod_range (fun i => ((krawPos n (massOrd n (digit n d r i))
    (digit n d c i) : ℂ) - (krawNeg n (massOrd n (digit n d r i)) (digit n d c i) : ℂ))) d).symm

/-! ## The machine functions -/

section Funs
variable (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) (x₀ : (Fin d → ℕ) → ℚ)

/-- The base weight at box position `c`. -/
def xv (c : ℕ) : ℂ := ((x₀ (dig n d c) : ℚ) : ℂ)

/-- The system table (rows × columns). -/
def sysC : ℕ → ℕ → ℂ := fun r c' =>
  entry n d ((rowL θn θd n d).getD r 0) ((colL n d B).getD c' 0)

/-- The right side, a sum over the whole box. -/
def rhsC : ℕ → ℂ := fun r =>
  -∑ c ∈ range ((n + 1) ^ d), xv n d x₀ c * entry n d ((rowL θn θd n d).getD r 0) c

/-- The solution of the Gram system. -/
def yC : ℕ → ℂ :=
  solve (rowL θn θd n d).length (gram (colL n d B).length (sysC θn θd n d B)) (rhsC θn θd n d x₀)

/-- `Mᵀ y` at box position `c`. -/
def FC (c : ℕ) : ℂ :=
  ∑ r ∈ range (rowL θn θd n d).length, entry n d ((rowL θn θd n d).getD r 0) c * yC θn θd n d B x₀ r

/-- The solved weight at box position `c`. -/
def outC (c : ℕ) : ℂ :=
  if B (dig n d c) then
    xv n d x₀ c + (FC θn θd n d B x₀ c - FC θn θd n d B x₀ ((n + 1) ^ d - 1 - c)) * 2⁻¹
  else xv n d x₀ c

end Funs

/-! ## Specification -/

theorem rowType_map (n d : ℕ) (ord : ℕ → ℕ) (L : List ℕ) (r : ℕ) :
    rowType ord (L.map (dig n d)) r = fun i => ord (dig n d (L.getD r 0) i) := by
  unfold rowType; rw [getD_map_dig]

theorem length_rowL (θn θd n d : ℕ) :
    (rowL θn θd n d).length = (cutRows (d := d) θn θd n).length := by
  rw [cutRows_eq, List.length_map]

theorem length_colL (n d : ℕ) (B : (Fin d → ℕ) → Bool) :
    (colL n d B).length = ((boxList d n).filter B).length := by
  rw [colsB_eq, List.length_map]

theorem sysC_eq (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) :
    sysC θn θd n d B = fun r c' => ((sysM n (massOrd n) (cutRows θn θd n)
      ((boxList d n).filter B) r c' : ℚ) : ℂ) := by
  funext r c'
  rw [cutRows_eq, colsB_eq]
  simp only [sysC, sysM, rowType_map, getD_map_dig, entry_eq]
  push_cast; rfl

theorem rhsC_eq (θn θd n d : ℕ) (x₀ : (Fin d → ℕ) → ℚ) :
    rhsC θn θd n d x₀ = fun r => ((sysRhs n (massOrd n) (cutRows θn θd n) x₀ r : ℚ) : ℂ) := by
  funext r
  rw [cutRows_eq]
  simp only [rhsC, sysRhs, rowType_map, typeMask_eq_range]
  push_cast
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [entry_eq]; rfl

theorem gram_cast (b : ℕ) (M : ℕ → ℕ → ℚ) :
    gram b (fun r c => ((M r c : ℚ) : ℂ)) = fun r s => ((gram b M r s : ℚ) : ℂ) := by
  funext r s; simp [gram]

theorem yC_eq (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) (x₀ : (Fin d → ℕ) → ℚ) (r : ℕ) :
    yC θn θd n d B x₀ r = ((solve (cutRows (d := d) θn θd n).length
      (gram ((boxList d n).filter B).length (sysM n (massOrd n) (cutRows θn θd n)
        ((boxList d n).filter B))) (sysRhs n (massOrd n) (cutRows θn θd n) x₀) r : ℚ) : ℂ) := by
  have h := solve_map (Rat.castHom ℂ) (cutRows (d := d) θn θd n).length
    (gram ((boxList d n).filter B).length (sysM n (massOrd n) (cutRows θn θd n)
      ((boxList d n).filter B))) (sysRhs n (massOrd n) (cutRows θn θd n) x₀)
  simp only [Rat.coe_castHom] at h
  rw [← congrFun h r, yC, length_rowL, length_colL, sysC_eq, rhsC_eq, gram_cast]

/-- `Mᵀ y` is the cast of the column coefficients read at the type. -/
theorem FC_eq (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) (x₀ : (Fin d → ℕ) → ℚ) (c : ℕ)
    (hB : B (dig n d c) = true) :
    FC θn θd n d B x₀ c = ((colVal ((boxList d n).filter B)
      (coef0 n (massOrd n) (cutRows θn θd n) ((boxList d n).filter B) x₀) (dig n d c) : ℚ) : ℂ) := by
  have hmem : dig n d c ∈ (boxList d n).filter B :=
    List.mem_filter.2 ⟨dig_mem_boxList n d c, hB⟩
  rw [colVal, if_pos hmem, coef0, gramSolve]
  push_cast
  unfold FC
  rw [length_rowL]
  refine sum_congr rfl fun r _ => ?_
  rw [yC_eq]
  congr 1
  have := congrFun (congrFun (sysC_eq θn θd n d B) r) (((boxList d n).filter B).idxOf (dig n d c))
  rw [← this]
  unfold sysC
  have hg := getD_idxOf ((boxList d n).filter B) hmem
  rw [colsB_eq, getD_map_dig] at hg
  rw [colsB_eq, entry_eq, entry_eq, hg]

/-- **The machine table is the solved weight** (for a band test symmetric under complements). -/
theorem outC_eq (θn θd n d : ℕ) (B : (Fin d → ℕ) → Bool) (x₀ : (Fin d → ℕ) → ℚ)
    (hB : ∀ u, (∀ i, u i ≤ n) → B (compl n u) = B u) (c : ℕ) (hc : c < (n + 1) ^ d) :
    outC θn θd n d B x₀ c = ((solvedWeight n (massOrd n) (cutRows θn θd n)
      ((boxList d n).filter B) x₀ (dig n d c) : ℚ) : ℂ) := by
  have hmem : dig n d c ∈ (boxList d n).filter B ↔ B (dig n d c) = true := by
    rw [List.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨dig_mem_boxList n d c, h⟩⟩
  unfold outC solvedWeight
  by_cases h : B (dig n d c) = true
  · have hc' : B (dig n d ((n + 1) ^ d - 1 - c)) = true := by
      rw [← dig_compl n d c hc, hB _ (dig_le n d c)]; exact h
    rw [if_pos h, if_pos (hmem.2 h), FC_eq _ _ _ _ _ _ _ h, FC_eq _ _ _ _ _ _ _ hc',
      ← dig_compl n d c hc, xv]
    push_cast; ring
  · rw [if_neg h, if_neg (fun h' => h (hmem.1 h'))]; rfl

end

end Cube.WeightTables
