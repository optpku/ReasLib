/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurentNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.SupplyLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LagData
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LagNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.QuotientCoefficients

/-!
# Factoring the delay from the first diagonal supply entry

An exact Laurent normal-form check identifies the first diagonal expression as
the product of the delay norm polynomial and the stored diagonal quotient.
On the unit circle at discount one, evaluation gives the squared modulus of
the delay times that quotient for every rational multiplier parameter.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Division

set_option maxRecDepth 32768 in
/-- Exact finite rational Laurent normalization gives the same list for the fast diagonal
expression of the block-zero lag polynomial and for the product of the squared delay
with the starting diagonal quotient. -/
theorem divisionDiagonal :
    normalForm (fastDiagonal normalizedLag0) =
      normalForm (laurentMultiply delayNorm startDiagonalQuotient) := by
  decide +kernel

/-- On the unit circle at discount one, entry `(0, 0)` of the supply symbol for
`paperWeights` is the squared modulus of the undamped delay times the evaluated
starting diagonal quotient. The quotient is the same for every rational multiplier
parameter, including both endpoints. -/
theorem diagonal_entry_division (γ : ℚ) {z : ℂ} (hz : ‖z‖ = 1) :
    supplySymbol paperWeights 1 γ z 0 0 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * evaluateLaurent startDiagonalQuotient z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [← evaluate_fastDiagonal normalizedLag0 hz (evaluate_normalizedLag 0 z) γ,
    evaluate_eq_of_normalForm divisionDiagonal z,
    evaluateLaurent_multiply _ _ hz0, evaluate_delayNorm_normSq hz]

end ADMM.UnitCircle.LowerCertificate.Division
