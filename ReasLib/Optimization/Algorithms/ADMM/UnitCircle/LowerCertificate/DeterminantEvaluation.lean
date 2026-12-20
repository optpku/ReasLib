/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.HermitianDeterminant
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.QuotientEvaluation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.QuotientNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentDivision

/-!
# Shifted supply determinants on the unit circle

At the start and lower relaxation endpoints, the integer determinant
convolutions evaluate on the unit circle to the determinants formed from the
Laurent quotients. Each real determinant is the product of the two diagonal
values shifted by the margin, minus the squared modulus of the cross entry.
The module identifies these expressions with the shifted supply determinants
at the two endpoints.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

open ADMM.RefinedEndpoint.Data

/-- The starting quotient determinant shifts both diagonal evaluations by the margin
and subtracts the cross evaluation times its conjugate. -/
noncomputable def startDeterminantExpression (z : ℂ) : ℂ :=
  (evaluateLaurent Division.startDiagonalQuotient z - (kappa : ℂ)) *
    (evaluateLaurent Division.startSecondQuotient z - (kappa : ℂ)) -
    evaluateLaurent Division.startCrossQuotient z * star (evaluateLaurent Division.startCrossQuotient z)

/-- The lower quotient determinant uses the common diagonal quotient and the lower
endpoint second diagonal and cross quotients, with the same shift by the margin. -/
noncomputable def lowerDeterminantExpression (z : ℂ) : ℂ :=
  (evaluateLaurent Division.startDiagonalQuotient z - (kappa : ℂ)) *
    (evaluateLaurent Division.lowerSecondQuotient z - (kappa : ℂ)) -
    evaluateLaurent Division.lowerCrossQuotient z * star (evaluateLaurent Division.lowerCrossQuotient z)

/-- On the unit circle, the starting integer determinant convolution evaluates to
the shifted determinant of the exact starting quotients. -/
theorem evaluate_startDeterminantVector {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent (Polynomial.RatLaurent.ofIntCoefficients (-512) determinantDenominator
      (determinantVector diagonalNumerators startSecondNumerators startCrossNumerators)) z =
      startDeterminantExpression z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [evaluate_determinantVector _ _ _ hz0, diagonal_representation,
    startSecond_representation, startCross_representation, startCross_reverse_eval hz]
  rfl

/-- On the unit circle, the lower endpoint integer determinant convolution evaluates
to the shifted determinant of the exact lower endpoint quotients. -/
theorem evaluate_lowerDeterminantVector {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent (Polynomial.RatLaurent.ofIntCoefficients (-512) determinantDenominator
      (determinantVector diagonalNumerators lowerSecondNumerators lowerCrossNumerators)) z =
      lowerDeterminantExpression z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [evaluate_determinantVector _ _ _ hz0, diagonal_representation,
    lowerSecond_representation, lowerCross_representation, lowerCross_reverse_eval hz]
  rfl

/-- On the unit circle, the starting diagonal quotients are real by symmetry. The real
part of the shifted determinant is the product of the shifted real diagonals minus
the squared modulus of the cross entry, including its imaginary part. -/
theorem startDeterminantExpression_re {z : ℂ} (hz : ‖z‖ = 1) :
    (startDeterminantExpression z).re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.startSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.startCrossQuotient z) := by
  unfold startDeterminantExpression
  rw [diagonal_eq_real hz, startSecond_eq_real hz]
  have hc : evaluateLaurent Division.startCrossQuotient z *
      star (evaluateLaurent Division.startCrossQuotient z) =
      (Complex.normSq (evaluateLaurent Division.startCrossQuotient z) : ℂ) := by
    simpa only [Complex.star_def] using Complex.mul_conj
      (evaluateLaurent Division.startCrossQuotient z)
  rw [hc]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, sub_zero, mul_zero, zero_mul, zero_sub]

/-- On the unit circle, the real part of the lower endpoint shifted determinant is
the product of the shifted real diagonal evaluations minus the squared modulus
of the cross evaluation. -/
theorem lowerDeterminantExpression_re {z : ℂ} (hz : ‖z‖ = 1) :
    (lowerDeterminantExpression z).re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.lowerSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.lowerCrossQuotient z) := by
  unfold lowerDeterminantExpression
  rw [diagonal_eq_real hz, lowerSecond_eq_real hz]
  have hc : evaluateLaurent Division.lowerCrossQuotient z *
      star (evaluateLaurent Division.lowerCrossQuotient z) =
      (Complex.normSq (evaluateLaurent Division.lowerCrossQuotient z) : ℂ) := by
    simpa only [Complex.star_def] using Complex.mul_conj
      (evaluateLaurent Division.lowerCrossQuotient z)
  rw [hc]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, sub_zero, mul_zero, zero_mul, zero_sub]

/-- On the unit circle, the shifted starting supply determinant is the starting
quotient determinant times the square of the squared delay modulus. The identity
includes zero frequency, where the delay factor vanishes. -/
theorem start_shifted_supply_determinant {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.det (supplySymbol paperWeights 1 ((377 / 200 : ℚ) : ℝ) z -
      ((Complex.normSq (delaySymbol 1 z) * (kappa : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) ^ 2 * startDeterminantExpression z := by
  have h := Matrix.IsHermitian.det_sub_smul_one_of_entries
    (supplySymbol_isHermitian paperWeights 1 ((377 / 200 : ℚ) : ℝ) z)
    (Complex.normSq (delaySymbol 1 z)) (kappa : ℝ)
    (evaluateLaurent Division.startDiagonalQuotient z)
    (evaluateLaurent Division.startSecondQuotient z)
    (evaluateLaurent Division.startCrossQuotient z)
    (Division.diagonal_entry_division (377 / 200) hz)
    (Division.start_second_entry_division hz) (Division.start_cross_entry_division hz)
  simpa only [startDeterminantExpression, Complex.ofReal_ratCast] using h

/-- On the unit circle, the shifted supply determinant at the lower relaxation
endpoint is the lower quotient determinant times the square of the squared delay modulus. -/
theorem lower_shifted_supply_determinant {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.det (supplySymbol paperWeights 1 ((75475298801 / 40000000000 : ℚ) : ℝ) z -
      ((Complex.normSq (delaySymbol 1 z) * (kappa : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) ^ 2 * lowerDeterminantExpression z := by
  have h := Matrix.IsHermitian.det_sub_smul_one_of_entries
    (supplySymbol_isHermitian paperWeights 1 ((75475298801 / 40000000000 : ℚ) : ℝ) z)
    (Complex.normSq (delaySymbol 1 z)) (kappa : ℝ)
    (evaluateLaurent Division.startDiagonalQuotient z)
    (evaluateLaurent Division.lowerSecondQuotient z)
    (evaluateLaurent Division.lowerCrossQuotient z)
    (Division.diagonal_entry_division (75475298801 / 40000000000) hz)
    (Division.lower_second_entry_division hz) (Division.lower_cross_entry_division hz)
  simpa only [lowerDeterminantExpression, Complex.ofReal_ratCast] using h

end ADMM.UnitCircle.LowerCertificate.Determinant
