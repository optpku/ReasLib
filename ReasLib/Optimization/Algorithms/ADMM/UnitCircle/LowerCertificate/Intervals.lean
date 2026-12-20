/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Interval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Subdivisions for the lower certificate

The diagonal, start determinant, and lower determinant certificates use separate
rational subdivisions of `[-1, 1]` into seven, nine, and twenty-four closed
subintervals respectively. For each subdivision, every real point of `[-1, 1]`
lies between a pair of consecutive cuts.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Coverage

/-- Exact pinned subdivision endpoints for the Diagonal certificate. -/
def diagonalCuts : Fin 8 → ℚ :=
  ![-1, (-3 / 4), (-1 / 2), 0, (1 / 2), (3 / 4), (7 / 8), 1]

/-- Every real point in `[-1, 1]` lies in a closed interval between two consecutive
rational cuts for the diagonal certificate. -/
theorem exists_mem_Icc_diagonalCuts {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ i : Fin 7, x ∈ Set.Icc ((diagonalCuts i.castSucc : ℚ) : ℝ)
      ((diagonalCuts i.succ : ℚ) : ℝ) := by
  apply Real.exists_mem_Icc_adjacent 6 (fun i ↦ (diagonalCuts i : ℝ))
  · simpa [diagonalCuts] using hx.1
  · have hlast : diagonalCuts (Fin.last 7) = 1 := rfl
    simpa only [hlast, Rat.cast_one] using hx.2

/-- Exact pinned subdivision endpoints for the StartDeterminant certificate. -/
def startDeterminantCuts : Fin 10 → ℚ :=
  ![-1, (-7 / 8), (-3 / 4), (-1 / 2), 0, (1 / 2), (3 / 4), (7 / 8), (15 / 16), 1]

/-- Every real point in `[-1, 1]` lies in a closed interval between two consecutive
rational cuts for the start determinant certificate. -/
theorem exists_mem_Icc_startDeterminantCuts {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ i : Fin 9, x ∈ Set.Icc ((startDeterminantCuts i.castSucc : ℚ) : ℝ)
      ((startDeterminantCuts i.succ : ℚ) : ℝ) := by
  apply Real.exists_mem_Icc_adjacent 8 (fun i ↦ (startDeterminantCuts i : ℝ))
  · simpa [startDeterminantCuts] using hx.1
  · have hlast : startDeterminantCuts (Fin.last 9) = 1 := rfl
    simpa only [hlast, Rat.cast_one] using hx.2

/-- Exact pinned subdivision endpoints for the LowerDeterminant certificate. -/
def lowerDeterminantCuts : Fin 25 → ℚ :=
  ![-1, (-31 / 32), (-15 / 16), (-7 / 8), (-3 / 4), (-23 / 32), (-91 / 128), (-45 / 64), (-11 / 16), (-5 / 8), (-1 / 2), 0, (1 / 2), (5 / 8), (11 / 16), (45 / 64), (91 / 128), (729 / 1024), (365 / 512), (183 / 256), (23 / 32), (3 / 4), (7 / 8), (15 / 16), 1]

/-- Every real point in `[-1, 1]` lies in a closed interval between two consecutive
rational cuts for the lower determinant certificate. -/
theorem exists_mem_Icc_lowerDeterminantCuts {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ i : Fin 24, x ∈ Set.Icc ((lowerDeterminantCuts i.castSucc : ℚ) : ℝ)
      ((lowerDeterminantCuts i.succ : ℚ) : ℝ) := by
  apply Real.exists_mem_Icc_adjacent 23 (fun i ↦ (lowerDeterminantCuts i : ℝ))
  · simpa [lowerDeterminantCuts] using hx.1
  · have hlast : lowerDeterminantCuts (Fin.last 24) = 1 := rfl
    simpa only [hlast, Rat.cast_one] using hx.2

end ADMM.UnitCircle.LowerCertificate.Coverage
