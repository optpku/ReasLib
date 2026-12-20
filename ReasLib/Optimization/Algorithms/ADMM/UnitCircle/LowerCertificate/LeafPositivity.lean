/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.Intervals
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalCoefficients
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantCoefficients
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantCoefficients
import Mathlib.Tactic.FinCases

/-!
# Positivity from the certificate subintervals

Each assembly theorem assumes strict positivity of a certificate polynomial on
every subinterval of its subdivision and deduces strict positivity on all of
`[-1, 1]`. The diagonal polynomial uses seven subintervals, the start determinant
uses nine, and the lower determinant uses twenty-four.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Coverage

/-- Strict positivity of the diagonal polynomial evaluation on each of its seven
closed subdivision intervals implies strict positivity on the whole interval `[-1, 1]`. -/
theorem diagonal_eval_pos_of_leaves
    (h00 : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) ((-3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h01 : ∀ x : ℝ, x ∈ Set.Icc ((-3 / 4) : ℝ) ((-1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h02 : ∀ x : ℝ, x ∈ Set.Icc ((-1 / 2) : ℝ) (0 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h03 : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) ((1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h04 : ∀ x : ℝ, x ∈ Set.Icc ((1 / 2) : ℝ) ((3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h05 : ∀ x : ℝ, x ∈ Set.Icc ((3 / 4) : ℝ) ((7 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    (h06 : ∀ x : ℝ, x ∈ Set.Icc ((7 / 8) : ℝ) (1 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.Diagonal x)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < Polynomial.Rat.evaluate Data.Diagonal x := by
  obtain ⟨i, hi⟩ := exists_mem_Icc_diagonalCuts hx
  fin_cases i
  · exact h00 x (by simpa [diagonalCuts] using hi)
  · exact h01 x (by simpa [diagonalCuts] using hi)
  · exact h02 x (by simpa [diagonalCuts] using hi)
  · exact h03 x (by simpa [diagonalCuts] using hi)
  · exact h04 x (by simpa [diagonalCuts] using hi)
  · exact h05 x (by simpa [diagonalCuts] using hi)
  · exact h06 x (by simpa [diagonalCuts] using hi)

/-- Strict positivity of the start determinant polynomial evaluation on each of its nine
closed subdivision intervals implies strict positivity on the whole interval `[-1, 1]`. -/
theorem startDeterminant_eval_pos_of_leaves
    (h00 : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) ((-7 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h01 : ∀ x : ℝ, x ∈ Set.Icc ((-7 / 8) : ℝ) ((-3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h02 : ∀ x : ℝ, x ∈ Set.Icc ((-3 / 4) : ℝ) ((-1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h03 : ∀ x : ℝ, x ∈ Set.Icc ((-1 / 2) : ℝ) (0 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h04 : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) ((1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h05 : ∀ x : ℝ, x ∈ Set.Icc ((1 / 2) : ℝ) ((3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h06 : ∀ x : ℝ, x ∈ Set.Icc ((3 / 4) : ℝ) ((7 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h07 : ∀ x : ℝ, x ∈ Set.Icc ((7 / 8) : ℝ) ((15 / 16) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    (h08 : ∀ x : ℝ, x ∈ Set.Icc ((15 / 16) : ℝ) (1 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.StartDeterminant x)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < Polynomial.Rat.evaluate Data.StartDeterminant x := by
  obtain ⟨i, hi⟩ := exists_mem_Icc_startDeterminantCuts hx
  fin_cases i
  · exact h00 x (by simpa [startDeterminantCuts] using hi)
  · exact h01 x (by simpa [startDeterminantCuts] using hi)
  · exact h02 x (by simpa [startDeterminantCuts] using hi)
  · exact h03 x (by simpa [startDeterminantCuts] using hi)
  · exact h04 x (by simpa [startDeterminantCuts] using hi)
  · exact h05 x (by simpa [startDeterminantCuts] using hi)
  · exact h06 x (by simpa [startDeterminantCuts] using hi)
  · exact h07 x (by simpa [startDeterminantCuts] using hi)
  · exact h08 x (by simpa [startDeterminantCuts] using hi)

/-- Strict positivity of the lower determinant polynomial evaluation on each of its twenty-four
closed subdivision intervals implies strict positivity on the whole interval `[-1, 1]`. -/
theorem lowerDeterminant_eval_pos_of_leaves
    (h00 : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) ((-31 / 32) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h01 : ∀ x : ℝ, x ∈ Set.Icc ((-31 / 32) : ℝ) ((-15 / 16) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h02 : ∀ x : ℝ, x ∈ Set.Icc ((-15 / 16) : ℝ) ((-7 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h03 : ∀ x : ℝ, x ∈ Set.Icc ((-7 / 8) : ℝ) ((-3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h04 : ∀ x : ℝ, x ∈ Set.Icc ((-3 / 4) : ℝ) ((-23 / 32) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h05 : ∀ x : ℝ, x ∈ Set.Icc ((-23 / 32) : ℝ) ((-91 / 128) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h06 : ∀ x : ℝ, x ∈ Set.Icc ((-91 / 128) : ℝ) ((-45 / 64) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h07 : ∀ x : ℝ, x ∈ Set.Icc ((-45 / 64) : ℝ) ((-11 / 16) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h08 : ∀ x : ℝ, x ∈ Set.Icc ((-11 / 16) : ℝ) ((-5 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h09 : ∀ x : ℝ, x ∈ Set.Icc ((-5 / 8) : ℝ) ((-1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h10 : ∀ x : ℝ, x ∈ Set.Icc ((-1 / 2) : ℝ) (0 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h11 : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) ((1 / 2) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h12 : ∀ x : ℝ, x ∈ Set.Icc ((1 / 2) : ℝ) ((5 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h13 : ∀ x : ℝ, x ∈ Set.Icc ((5 / 8) : ℝ) ((11 / 16) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h14 : ∀ x : ℝ, x ∈ Set.Icc ((11 / 16) : ℝ) ((45 / 64) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h15 : ∀ x : ℝ, x ∈ Set.Icc ((45 / 64) : ℝ) ((91 / 128) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h16 : ∀ x : ℝ, x ∈ Set.Icc ((91 / 128) : ℝ) ((729 / 1024) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h17 : ∀ x : ℝ, x ∈ Set.Icc ((729 / 1024) : ℝ) ((365 / 512) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h18 : ∀ x : ℝ, x ∈ Set.Icc ((365 / 512) : ℝ) ((183 / 256) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h19 : ∀ x : ℝ, x ∈ Set.Icc ((183 / 256) : ℝ) ((23 / 32) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h20 : ∀ x : ℝ, x ∈ Set.Icc ((23 / 32) : ℝ) ((3 / 4) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h21 : ∀ x : ℝ, x ∈ Set.Icc ((3 / 4) : ℝ) ((7 / 8) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h22 : ∀ x : ℝ, x ∈ Set.Icc ((7 / 8) : ℝ) ((15 / 16) : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    (h23 : ∀ x : ℝ, x ∈ Set.Icc ((15 / 16) : ℝ) (1 : ℝ) →
      0 < Polynomial.Rat.evaluate Data.LowerDeterminant x)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < Polynomial.Rat.evaluate Data.LowerDeterminant x := by
  obtain ⟨i, hi⟩ := exists_mem_Icc_lowerDeterminantCuts hx
  fin_cases i
  · exact h00 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h01 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h02 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h03 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h04 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h05 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h06 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h07 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h08 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h09 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h10 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h11 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h12 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h13 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h14 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h15 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h16 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h17 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h18 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h19 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h20 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h21 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h22 x (by simpa [lowerDeterminantCuts] using hi)
  · exact h23 x (by simpa [lowerDeterminantCuts] using hi)

end ADMM.UnitCircle.LowerCertificate.Coverage
