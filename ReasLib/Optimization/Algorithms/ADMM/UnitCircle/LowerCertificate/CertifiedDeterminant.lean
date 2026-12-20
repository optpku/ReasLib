/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantEvaluation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantConvolutionChecks
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantConvolution

/-!
# Exact determinants for the ADMM lower certificate

Exact integer convolution certifies the stored Laurent coefficients for the
shifted quotient determinants at the start and lower parameters. On the unit
circle, the real part of each determinant is the product of the shifted real
diagonals minus the squared modulus of the complex cross entry.

Each shifted supply determinant factors as the corresponding Laurent
evaluation times the fourth power of the modulus of the delay symbol.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

open ADMM.RefinedEndpoint.Data Polynomial.RatLaurent

/-- On the unit circle, exact integer convolution gives the coefficients of the stored
start Laurent polynomial, whose evaluation equals the shifted quotient determinant. -/
theorem evaluate_startDeterminantLaurent {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent startDeterminantLaurent z = startDeterminantExpression z := by
  rw [startDeterminantLaurent, startDeterminantNumerators_eq_determinantVector]
  exact evaluate_startDeterminantVector hz

/-- On the unit circle, exact integer convolution gives the coefficients of the stored
lower Laurent polynomial, whose evaluation equals the shifted quotient determinant. -/
theorem evaluate_lowerDeterminantLaurent {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent lowerDeterminantLaurent z = lowerDeterminantExpression z := by
  rw [lowerDeterminantLaurent, lowerDeterminantNumerators_eq_determinantVector]
  exact evaluate_lowerDeterminantVector hz

/-- On the unit circle, the real part of the start Laurent determinant equals the
product of the shifted real diagonals minus the squared modulus of the cross entry,
including its imaginary contribution. -/
theorem startDeterminantLaurent_re {z : ℂ} (hz : ‖z‖ = 1) :
    (evaluateLaurent startDeterminantLaurent z).re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.startSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.startCrossQuotient z) := by
  rw [evaluate_startDeterminantLaurent hz]
  exact startDeterminantExpression_re hz

/-- On the unit circle, the real part of the lower Laurent determinant equals the
product of the shifted real diagonals minus the squared modulus of the cross entry,
including its imaginary contribution. -/
theorem lowerDeterminantLaurent_re {z : ℂ} (hz : ‖z‖ = 1) :
    (evaluateLaurent lowerDeterminantLaurent z).re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.lowerSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.lowerCrossQuotient z) := by
  rw [evaluate_lowerDeterminantLaurent hz]
  exact lowerDeterminantExpression_re hz

/-- On the entire unit circle, the shifted start supply determinant factors as the
start Laurent determinant evaluation times the square of the squared delay modulus. -/
theorem det_startShiftedSupply_eq {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.det (supplySymbol paperWeights 1 ((377 / 200 : ℚ) : ℝ) z -
      ((Complex.normSq (delaySymbol 1 z) * (kappa : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) ^ 2 * evaluateLaurent startDeterminantLaurent z := by
  rw [evaluate_startDeterminantLaurent hz]
  exact start_shifted_supply_determinant hz

/-- On the entire unit circle, the shifted lower supply determinant factors as the
lower Laurent determinant evaluation times the square of the squared delay modulus. -/
theorem det_lowerShiftedSupply_eq {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.det (supplySymbol paperWeights 1 ((75475298801 / 40000000000 : ℚ) : ℝ) z -
      ((Complex.normSq (delaySymbol 1 z) * (kappa : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) ^ 2 * evaluateLaurent lowerDeterminantLaurent z := by
  rw [evaluate_lowerDeterminantLaurent hz]
  exact lower_shifted_supply_determinant hz

end ADMM.UnitCircle.LowerCertificate.Determinant
