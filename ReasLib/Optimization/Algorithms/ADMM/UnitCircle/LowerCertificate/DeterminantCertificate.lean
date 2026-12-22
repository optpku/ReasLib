/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantCertificateEvaluation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantPowerChecks
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantPowerChecks
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CertifiedDeterminant

/-!
# Unit-circle evaluation of the determinant certificates

At a unit-norm complex point, evaluating either endpoint's rational certificate
polynomial at the real coordinate gives the real part of its shifted Laurent
determinant. The resulting value is the product of the two diagonal quotient real
parts after subtracting the margin `κ` from each, minus the squared norm of the
cross quotient.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

open ADMM.RefinedEndpoint.Data

/-- On the unit circle, the start interval-certificate polynomial evaluated
at the real coordinate equals the real part of the start shifted determinant
Laurent polynomial. -/
theorem startCertificate_eval {z : ℂ} (hz : ‖z‖ = 1) :
    Polynomial.Rat.evaluate Data.StartDeterminant z.re = (evaluateLaurent Determinant.startDeterminantLaurent z).re := by
  rw [← startLaurent_eval_of_coefficients startPowerCoefficients_eq]
  exact (evaluateLaurent_re _ hz).symm

/-- On the unit circle, the lower interval-certificate polynomial evaluated
at the real coordinate equals the real part of the lower shifted determinant
Laurent polynomial. -/
theorem lowerCertificate_eval {z : ℂ} (hz : ‖z‖ = 1) :
    Polynomial.Rat.evaluate Data.LowerDeterminant z.re = (evaluateLaurent Determinant.lowerDeterminantLaurent z).re := by
  rw [← lowerLaurent_eval_of_coefficients lowerPowerCoefficients_eq]
  exact (evaluateLaurent_re _ hz).symm

/-- On the unit circle, the polynomial in the start Bernstein certificate
equals the shifted minor of the three exactly divided supply entries. -/
theorem startCertificate_eq_shiftedMinor {z : ℂ} (hz : ‖z‖ = 1) :
    Polynomial.Rat.evaluate Data.StartDeterminant z.re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.startSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.startCrossQuotient z) := by
  rw [startCertificate_eval hz]
  exact Determinant.startDeterminantLaurent_re hz

/-- On the unit circle, the polynomial in the lower Bernstein certificate
equals the shifted minor of the three exactly divided supply entries. -/
theorem lowerCertificate_eq_shiftedMinor {z : ℂ} (hz : ‖z‖ = 1) :
    Polynomial.Rat.evaluate Data.LowerDeterminant z.re =
      ((evaluateLaurent Division.startDiagonalQuotient z).re - (kappa : ℝ)) *
      ((evaluateLaurent Division.lowerSecondQuotient z).re - (kappa : ℝ)) -
        Complex.normSq (evaluateLaurent Division.lowerCrossQuotient z) := by
  rw [lowerCertificate_eval hz]
  exact Determinant.lowerDeterminantLaurent_re hz

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
