/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentNumerators

/-!
# Conjugation and reality of the Laurent quotients

On the unit circle, negating Laurent exponents conjugates the evaluation. The
reversed integer numerator lists represent these conjugate quotients after
rescaling by the common denominator. Symmetry of the diagonal lists then shows
that the shared first diagonal and both second diagonals are real-valued, while
reversal of each cross numerator list gives the corresponding conjugate cross entry.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

/-- If the converted reversed numerator list is the reversed quotient with all exponents
negated, its evaluation at every unit-circle point is the conjugate of the quotient evaluation. -/
theorem evaluate_reversed_quotient {p : List ℤ} {q : Laurent}
    (hstar : Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
      p.reverse = laurentStar q.reverse)
    {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent
      (Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
        p.reverse) z =
      star (evaluateLaurent q z) := by
  rw [hstar, evaluateLaurent_star _ hz, evaluateLaurent_reverse]

/-- Given the forward representation and reversed star representation, symmetry of the numerator
list gives real-valuedness on the unit circle, including zero frequency, without division
by the delay factor. -/
theorem quotient_eq_real_of_symmetric {p : List ℤ} {q : Laurent}
    (hrep : Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
      p = q)
    (hstar : Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
      p.reverse = laurentStar q.reverse)
    (hsym : p.reverse = p) {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent q z = ((evaluateLaurent q z).re : ℂ) := by
  have h := evaluate_reversed_quotient hstar hz
  rw [hsym, hrep] at h
  have hc : star (evaluateLaurent q z) = evaluateLaurent q z := h.symm
  exact (Complex.conj_eq_iff_re.mp (by simpa only [Complex.star_def] using hc)).symm

/-- The diagonal quotient shared by the two endpoints is real-valued on the unit circle. -/
theorem diagonal_eq_real {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent Division.startDiagonalQuotient z =
      ((evaluateLaurent Division.startDiagonalQuotient z).re : ℂ) :=
  quotient_eq_real_of_symmetric diagonal_representation diagonal_star_representation
    diagonal_symmetric hz

/-- The starting endpoint's second diagonal quotient is real-valued on the unit circle. -/
theorem startSecond_eq_real {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent Division.startSecondQuotient z =
      ((evaluateLaurent Division.startSecondQuotient z).re : ℂ) :=
  quotient_eq_real_of_symmetric startSecond_representation startSecond_star_representation
    startSecond_symmetric hz

/-- The lower endpoint's second diagonal quotient is real-valued on the unit circle. -/
theorem lowerSecond_eq_real {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent Division.lowerSecondQuotient z =
      ((evaluateLaurent Division.lowerSecondQuotient z).re : ℂ) :=
  quotient_eq_real_of_symmetric lowerSecond_representation lowerSecond_star_representation
    lowerSecond_symmetric hz

/-- The starting endpoint's reversed cross numerator list, converted at exponent `-256`
with the common denominator, evaluates to the conjugate of the starting cross quotient
on the unit circle. -/
theorem startCross_reverse_eval {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent
      (Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
        startCrossNumerators.reverse) z =
      star (evaluateLaurent Division.startCrossQuotient z) :=
  evaluate_reversed_quotient startCross_star_representation hz

/-- The lower endpoint's reversed cross numerator list, converted at exponent `-256`
with the common denominator, evaluates to the conjugate of the lower cross quotient
on the unit circle. -/
theorem lowerCross_reverse_eval {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent
      (Polynomial.RatLaurent.ofIntCoefficients (-256) Leaves.diagonalDenominator
        lowerCrossNumerators.reverse) z =
      star (evaluateLaurent Division.lowerCrossQuotient z) :=
  evaluate_reversed_quotient lowerCross_star_representation hz

end ADMM.UnitCircle.LowerCertificate.Determinant
