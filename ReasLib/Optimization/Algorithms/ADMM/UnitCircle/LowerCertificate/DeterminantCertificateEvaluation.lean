/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantChebyshevEvaluation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantPowerCoefficients
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Evaluating the determinant certificates

For each endpoint, equality of the monomial coefficients in degrees 0 through
512 identifies the direct Chebyshev expansion with the scaled integer
coefficients of the interval certificate. Canceling the common scale then gives
equality of the real polynomial associated to the Laurent determinant and the
rational certificate polynomial at every real input.
-/

public section

set_option maxRecDepth 8192

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

open scoped BigOperators

/-- If the start determinant's direct Chebyshev expansion coefficients agree with
the scaled certificate numerators in degrees 0 through 512, its Laurent real
polynomial agrees at every real input with the rational interval certificate. -/
theorem startLaurent_eval_of_coefficients
    (h : ∀ i : Fin 513, startLeftCoefficient i = startRightCoefficient i)
    (x : ℝ) :
    (realPolynomial startLaurent).eval x = Polynomial.Rat.evaluate Data.StartDeterminant x := by
  rw [startLaurent_direct_eval, startDirectPolynomial, directChebExpansion]
  have hi : List.ofFn (fun j : Fin 513 ↦
      directChebCoefficient FirstKind512.tree.get 512 startChebWeight j) =
      List.ofFn (fun j : Fin 513 ↦ startScale *
        Data.IntegerPolynomials.StartDeterminant.coefficients.get j) := by
    congr 1
    funext j
    exact h j
  rw [hi, Data.IntegerPolynomials.StartDeterminant.roundtrip, Polynomial.Rat.evaluate_scale]
  simp only [Polynomial.Int.toRational, List.map_ofFn, Function.comp_def]
  rw [Polynomial.Rat.evaluate_ofFn, Polynomial.Rat.evaluate_ofFn]
  simp only [_root_.Rat.cast_mul, _root_.Rat.cast_intCast, _root_.Rat.cast_div,
    _root_.Rat.cast_one, Int.cast_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hs : (startScale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt startScale_pos)
  rw [← startScale_denominator, Int.cast_mul, mul_div_mul_left _ _ hs]
  simp only [div_eq_inv_mul, mul_one]

/-- If the lower determinant's direct Chebyshev expansion coefficients agree with
the scaled certificate numerators in degrees 0 through 512, its Laurent real
polynomial agrees at every real input with the rational interval certificate. -/
theorem lowerLaurent_eval_of_coefficients
    (h : ∀ i : Fin 513, lowerLeftCoefficient i = lowerRightCoefficient i)
    (x : ℝ) :
    (realPolynomial lowerLaurent).eval x = Polynomial.Rat.evaluate Data.LowerDeterminant x := by
  rw [lowerLaurent_direct_eval, lowerDirectPolynomial, directChebExpansion]
  have hi : List.ofFn (fun j : Fin 513 ↦
      directChebCoefficient FirstKind512.tree.get 512 lowerChebWeight j) =
      List.ofFn (fun j : Fin 513 ↦ lowerScale *
        Data.IntegerPolynomials.LowerDeterminant.coefficients.get j) := by
    congr 1
    funext j
    exact h j
  rw [hi, Data.IntegerPolynomials.LowerDeterminant.roundtrip, Polynomial.Rat.evaluate_scale]
  simp only [Polynomial.Int.toRational, List.map_ofFn, Function.comp_def]
  rw [Polynomial.Rat.evaluate_ofFn, Polynomial.Rat.evaluate_ofFn]
  simp only [_root_.Rat.cast_mul, _root_.Rat.cast_intCast, _root_.Rat.cast_div,
    _root_.Rat.cast_one, Int.cast_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hs : (lowerScale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt lowerScale_pos)
  rw [← lowerScale_denominator, Int.cast_mul, mul_div_mul_left _ _ hs]
  simp only [div_eq_inv_mul, mul_one]

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
