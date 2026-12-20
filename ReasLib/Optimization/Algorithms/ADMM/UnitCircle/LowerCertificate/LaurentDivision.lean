/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurentNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.SupplyLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LagData
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LagNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.QuotientCoefficients

/-!
# Delay factorization of the endpoint supply entries

Exact rational Laurent normalization verifies the factorization of the
second diagonal and cross entries at the start and lower relaxation
endpoints. On the unit circle, each of these discount-one supply entries
is the squared modulus of the undamped delay times the evaluation of its
corresponding Laurent quotient.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Division

set_option maxRecDepth 32768 in
/-- At the lower relaxation endpoint, finite normalization of the exact rational Laurent
coefficients gives the same normal form for the cross entry from lag blocks 0 and 1 as for
the product of the squared-delay Laurent expression and the lower cross quotient. -/
theorem lowerCross_normalForm_eq :
    normalForm (fastCross (75475298801 / 40000000000) normalizedLag0 normalizedLag1) =
      normalForm (laurentMultiply delayNorm lowerCrossQuotient) := by
  decide +kernel

set_option maxRecDepth 32768 in
/-- At the lower relaxation endpoint, exact finite rational Laurent normalization gives the
same list for the reduced second diagonal expression on lag block 0 and the product of
the squared-delay Laurent expression with the lower second diagonal quotient. -/
theorem lowerSecond_normalForm_eq :
    normalForm (fastSecond (75475298801 / 40000000000) normalizedLag0) =
      normalForm (laurentMultiply delayNorm lowerSecondQuotient) := by
  decide +kernel

set_option maxRecDepth 32768 in
/-- At the starting relaxation parameter `377 / 200`, finite normalization gives the same
list of exact rational Laurent terms for the cross expression on lag blocks 0 and 1 and for
the product of the squared-delay Laurent factor with the starting cross quotient. -/
theorem startCross_normalForm_eq :
    normalForm (fastCross (377 / 200) normalizedLag0 normalizedLag1) =
      normalForm (laurentMultiply delayNorm startCrossQuotient) := by
  decide +kernel

set_option maxRecDepth 32768 in
/-- At the starting relaxation parameter `377 / 200`, finite normalization gives the same
list of exact rational Laurent terms for the reduced second diagonal entry on lag block 0
and for the product of the squared-delay Laurent factor with the starting second diagonal
quotient. -/
theorem startSecond_normalForm_eq :
    normalForm (fastSecond (377 / 200) normalizedLag0) =
      normalForm (laurentMultiply delayNorm startSecondQuotient) := by
  decide +kernel

/-- On the unit circle at the starting relaxation parameter `377 / 200`,
entry `(1, 1)` of the discount-one supply symbol for `paperWeights` factors as
the squared modulus of the undamped delay times the evaluated starting second diagonal
Laurent quotient. -/
theorem start_second_entry_division {z : ℂ} (hz : ‖z‖ = 1) :
    supplySymbol paperWeights 1 ((377 / 200 : ℚ) : ℝ) z 1 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * evaluateLaurent startSecondQuotient z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [← evaluate_fastSecond (377 / 200) normalizedLag0 hz (evaluate_normalizedLag 0 z),
    evaluate_eq_of_normalForm startSecond_normalForm_eq z,
    evaluateLaurent_multiply _ _ hz0, evaluate_delayNorm_normSq hz]

/-- On the unit circle at the starting relaxation parameter `377 / 200`,
entry `(0, 1)` of the discount-one supply symbol for `paperWeights` factors as
the squared modulus of the undamped delay times the evaluated starting cross
Laurent quotient. -/
theorem start_cross_entry_division {z : ℂ} (hz : ‖z‖ = 1) :
    supplySymbol paperWeights 1 ((377 / 200 : ℚ) : ℝ) z 0 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * evaluateLaurent startCrossQuotient z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [← evaluate_fastCross (377 / 200) normalizedLag0 normalizedLag1 hz
    (evaluate_normalizedLag 0 z) (evaluate_normalizedLag 1 z),
    evaluate_eq_of_normalForm startCross_normalForm_eq z,
    evaluateLaurent_multiply _ _ hz0, evaluate_delayNorm_normSq hz]

/-- On the unit circle at the lower relaxation endpoint `75475298801 / 40000000000`,
entry `(1, 1)` of the discount-one supply symbol for `paperWeights` factors as
the squared modulus of the undamped delay times the evaluated lower second diagonal
Laurent quotient. -/
theorem lower_second_entry_division {z : ℂ} (hz : ‖z‖ = 1) :
    supplySymbol paperWeights 1 ((75475298801 / 40000000000 : ℚ) : ℝ) z 1 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * evaluateLaurent lowerSecondQuotient z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [← evaluate_fastSecond (75475298801 / 40000000000) normalizedLag0 hz
    (evaluate_normalizedLag 0 z), evaluate_eq_of_normalForm lowerSecond_normalForm_eq z,
    evaluateLaurent_multiply _ _ hz0, evaluate_delayNorm_normSq hz]

/-- On the unit circle at the lower relaxation endpoint `75475298801 / 40000000000`,
entry `(0, 1)` of the discount-one supply symbol for `paperWeights` factors as
the squared modulus of the undamped delay times the evaluated lower cross
Laurent quotient. -/
theorem lower_cross_entry_division {z : ℂ} (hz : ‖z‖ = 1) :
    supplySymbol paperWeights 1 ((75475298801 / 40000000000 : ℚ) : ℝ) z 0 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * evaluateLaurent lowerCrossQuotient z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [← evaluate_fastCross (75475298801 / 40000000000) normalizedLag0 normalizedLag1 hz
    (evaluate_normalizedLag 0 z) (evaluate_normalizedLag 1 z),
    evaluate_eq_of_normalForm lowerCross_normalForm_eq z,
    evaluateLaurent_multiply _ _ hz0, evaluate_delayNorm_normSq hz]

end ADMM.UnitCircle.LowerCertificate.Division
