/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data00
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data01
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data02
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data03
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data04
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data05
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data06
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data07
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data08
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data09
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data10
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data11
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data12
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Data13

/-!
# Continuous prime-counting estimate from the extended FKS Table 4

The table contains 13,590 cells. The kernel checks the analytic inequality on
each cell and verifies that their union covers [exp 10, exp 20000].
The prime-counting bounds at the published rows are explicit hypotheses.
-/

namespace FKS2.PrimeCounting

open Real

/-- Fiori–Kadiri–Swidinsky, extended Table 4. -/
def cells : List Cell :=
  cells_00 ++ cells_01 ++ cells_02 ++ cells_03 ++
  cells_04 ++ cells_05 ++ cells_06 ++ cells_07 ++
  cells_08 ++ cells_09 ++ cells_10 ++ cells_11 ++
  cells_12 ++ cells_13

theorem cells_checked : corollary22.checkRange cells 10 20000 = true := by
  have h := Curve.checkRange_append cells_00_checked cells_01_checked
  have h := Curve.checkRange_append h cells_02_checked
  have h := Curve.checkRange_append h cells_03_checked
  have h := Curve.checkRange_append h cells_04_checked
  have h := Curve.checkRange_append h cells_05_checked
  have h := Curve.checkRange_append h cells_06_checked
  have h := Curve.checkRange_append h cells_07_checked
  have h := Curve.checkRange_append h cells_08_checked
  have h := Curve.checkRange_append h cells_09_checked
  have h := Curve.checkRange_append h cells_10_checked
  have h := Curve.checkRange_append h cells_11_checked
  have h := Curve.checkRange_append h cells_12_checked
  have h := Curve.checkRange_append h cells_13_checked
  exact h

/-- Uniform estimate using the tabulated prime-counting bounds. -/
theorem Eπ_le_corollary22 (hrows : ∀ c ∈ cells, PrimeError.NumericalBound Eπ (c.eps : ℝ) (exp (c.b : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (exp 10) (exp 20000)) :
    Eπ x ≤ PrimeError.admissible 9.2211 (3/2) 0.8476 1 x := by
  apply corollary22_encloses.le_on_range cells_checked (by decide) hrows
  simpa using hx

end FKS2.PrimeCounting
