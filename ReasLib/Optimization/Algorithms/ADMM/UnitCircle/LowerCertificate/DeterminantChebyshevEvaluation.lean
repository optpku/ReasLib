/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.ChebyshevTree512Validity
public import ReasLib.Algebra.Polynomial.RatLaurentChebyshevCache
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantChebyshev

/-!
# Chebyshev evaluation of the endpoint determinants

Pairing opposite Laurent exponents expresses the start and lower endpoint
determinants as real polynomials. This module identifies their evaluations
with those of the cached Chebyshev transforms divided by the common determinant
denominator. It also gives the same evaluation formula using direct expansion
against the first-kind Chebyshev coefficient rows through degree 512.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

/-- At every real input, the start endpoint determinant polynomial evaluates to the
evaluation of its cached Chebyshev transform coefficients cast to rationals, divided
by the common determinant denominator. -/
theorem startLaurent_real_eval (x : ℝ) :
    (realPolynomial Determinant.startDeterminantLaurent).eval x =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational startChebPolynomial) x /
        Determinant.determinantDenominator := by
  rw [realPolynomial_perm startLaurent_perm_paired, startPaired]
  have h := Polynomial.Chebyshev.eval_realPolynomial_pairedLaurent_sub_eq
    FirstKind512.tree.get 512 Polynomial.Chebyshev.tree512_cache_valid
    512 (by rfl) (Determinant.startDeterminantCoefficient 512) Determinant.determinantDenominator
    (fun i ↦ Determinant.startDeterminantCoefficient (i.val + 513))
    (fun i ↦ Determinant.startDeterminantCoefficient (511 - i.val)) startChebWeight 0
    (by simp only [startChebWeight, Fin.cases_zero, sub_zero])
    (by intro i; rfl) x
  simpa only [Rat.cast_zero, sub_zero, startChebPolynomial] using h

/-- At every real input, the lower endpoint determinant polynomial evaluates to the
evaluation of its cached Chebyshev transform coefficients cast to rationals, divided
by the common determinant denominator. -/
theorem lowerLaurent_real_eval (x : ℝ) :
    (realPolynomial Determinant.lowerDeterminantLaurent).eval x =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational lowerChebPolynomial) x /
        Determinant.determinantDenominator := by
  rw [realPolynomial_perm lowerLaurent_perm_paired, lowerPaired]
  have h := Polynomial.Chebyshev.eval_realPolynomial_pairedLaurent_sub_eq
    FirstKind512.tree.get 512 Polynomial.Chebyshev.tree512_cache_valid
    512 (by rfl) (Determinant.lowerDeterminantCoefficient 512) Determinant.determinantDenominator
    (fun i ↦ Determinant.lowerDeterminantCoefficient (i.val + 513))
    (fun i ↦ Determinant.lowerDeterminantCoefficient (511 - i.val)) lowerChebWeight 0
    (by simp only [lowerChebWeight, Fin.cases_zero, sub_zero])
    (by intro i; rfl) x
  simpa only [Rat.cast_zero, sub_zero, lowerChebPolynomial] using h

/-- Integer power coefficients for the start endpoint determinant obtained by directly
expanding its weights against the first-kind Chebyshev rows through degree 512. -/
def startDirectPolynomial : List ℤ :=
  directChebExpansion FirstKind512.tree.get 512 startChebWeight

/-- Integer power coefficients for the lower endpoint determinant obtained by directly
expanding its weights against the first-kind Chebyshev rows through degree 512. -/
def lowerDirectPolynomial : List ℤ :=
  directChebExpansion FirstKind512.tree.get 512 lowerChebWeight

/-- At every real input, the start endpoint determinant polynomial evaluates to the
evaluation of its direct Chebyshev expansion coefficients cast to rationals, divided
by the common determinant denominator. -/
theorem startLaurent_direct_eval (x : ℝ) :
    (realPolynomial Determinant.startDeterminantLaurent).eval x =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational startDirectPolynomial) x /
        Determinant.determinantDenominator := by
  rw [startLaurent_real_eval]
  have h := Polynomial.Int.evaluate_directChebyshevTransform_eq
    FirstKind512.tree.get 512 Polynomial.Chebyshev.tree512_cache_valid 512 (by rfl)
    startChebWeight x
  simpa only [startChebPolynomial, startDirectPolynomial] using
    congrArg (fun y : ℝ ↦ y / (Determinant.determinantDenominator : ℝ)) h.symm

/-- At every real input, the lower endpoint determinant polynomial evaluates to the
evaluation of its direct Chebyshev expansion coefficients cast to rationals, divided
by the common determinant denominator. -/
theorem lowerLaurent_direct_eval (x : ℝ) :
    (realPolynomial Determinant.lowerDeterminantLaurent).eval x =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational lowerDirectPolynomial) x /
        Determinant.determinantDenominator := by
  rw [lowerLaurent_real_eval]
  have h := Polynomial.Int.evaluate_directChebyshevTransform_eq
    FirstKind512.tree.get 512 Polynomial.Chebyshev.tree512_cache_valid 512 (by rfl)
    lowerChebWeight x
  simpa only [lowerChebPolynomial, lowerDirectPolynomial] using
    congrArg (fun y : ℝ ↦ y / (Determinant.determinantDenominator : ℝ)) h.symm

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
