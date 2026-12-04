/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Algebra.Polynomial.ChebyshevCache
public import ReasLib.Algebra.Polynomial.ChebyshevTree512
public import ReasLib.Algebra.Polynomial.IntLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

/-!
# Chebyshev transforms of the endpoint determinants

The start and lower Laurent determinants have exponents from −512 through 512.
Pairing opposite exponents preserves the Laurent term lists up to permutation.
The constant numerator gives the degree-zero weight, and each positive-degree
weight is the sum of the two paired numerators. Applying the cached first-kind
Chebyshev rows gives integer coefficients in the monomial basis.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

/-- Rational Laurent terms for the start endpoint determinant in increasing exponent order,
with exponents from −512 through 512 and the common determinant denominator. -/
def startLaurent : Laurent :=
  _root_.Polynomial.RatLaurent.ofIntCoefficients (-512)
    Determinant.determinantDenominator Determinant.startDeterminantNumerators

/-- Rational Laurent terms for the start endpoint determinant, ordered by the zero term followed
by each positive exponent paired with its negative. -/
def startPaired : Laurent :=
  pairedLaurent 512
    ((Determinant.startDeterminantCoefficient 512 : ℚ) / Determinant.determinantDenominator)
    (fun i ↦ (Determinant.startDeterminantCoefficient (i.val + 513) : ℚ) / Determinant.determinantDenominator)
    (fun i ↦ (Determinant.startDeterminantCoefficient (511 - i.val) : ℚ) / Determinant.determinantDenominator)

/-- The ascending and paired Laurent term lists for the start endpoint determinant are permutations. -/
theorem startLaurent_perm_paired : startLaurent.Perm startPaired := by
  exact _root_.Polynomial.RatLaurent.ofIntCoefficients_perm_pairedLaurent 512
    Determinant.determinantDenominator Determinant.startDeterminantNumerators
    Determinant.startDeterminant_length Determinant.startDeterminantCoefficient
    (fun i hi ↦ (Determinant.startDeterminantCoefficient_getD i hi).symm)
    (_root_.Polynomial.RatLaurent.windowExponents_perm_pairedExponents 512)

/-- Integer Chebyshev weights for the start endpoint determinant. Degree zero uses the central
Laurent numerator, and positive degrees sum the numerators at opposite exponents. -/
def startChebWeight : Fin 513 → ℤ :=
  Fin.cases (Determinant.startDeterminantCoefficient 512)
    (fun i ↦ Determinant.startDeterminantCoefficient (i.val + 513) +
      Determinant.startDeterminantCoefficient (511 - i.val))

/-- Integer power coefficients obtained by transforming the start determinant weights
using the cached first-kind Chebyshev rows of degrees zero through 512. -/
def startChebPolynomial : List ℤ :=
  IntegerCoefficients.chebyshevTransform FirstKind512.tree.get 512
    startChebWeight

/-- Rational Laurent terms for the lower endpoint determinant in increasing exponent order,
with exponents from −512 through 512 and the common determinant denominator. -/
def lowerLaurent : Laurent :=
  _root_.Polynomial.RatLaurent.ofIntCoefficients (-512)
    Determinant.determinantDenominator Determinant.lowerDeterminantNumerators

/-- Rational Laurent terms for the lower endpoint determinant, ordered by the zero term followed
by each positive exponent paired with its negative. -/
def lowerPaired : Laurent :=
  pairedLaurent 512
    ((Determinant.lowerDeterminantCoefficient 512 : ℚ) / Determinant.determinantDenominator)
    (fun i ↦ (Determinant.lowerDeterminantCoefficient (i.val + 513) : ℚ) / Determinant.determinantDenominator)
    (fun i ↦ (Determinant.lowerDeterminantCoefficient (511 - i.val) : ℚ) / Determinant.determinantDenominator)

/-- The ascending and paired Laurent term lists for the lower endpoint determinant are permutations. -/
theorem lowerLaurent_perm_paired : lowerLaurent.Perm lowerPaired := by
  exact _root_.Polynomial.RatLaurent.ofIntCoefficients_perm_pairedLaurent 512
    Determinant.determinantDenominator Determinant.lowerDeterminantNumerators
    Determinant.lowerDeterminant_length Determinant.lowerDeterminantCoefficient
    (fun i hi ↦ (Determinant.lowerDeterminantCoefficient_getD i hi).symm)
    (_root_.Polynomial.RatLaurent.windowExponents_perm_pairedExponents 512)

/-- Integer Chebyshev weights for the lower endpoint determinant. Degree zero uses the central
Laurent numerator, and positive degrees sum the numerators at opposite exponents. -/
def lowerChebWeight : Fin 513 → ℤ :=
  Fin.cases (Determinant.lowerDeterminantCoefficient 512)
    (fun i ↦ Determinant.lowerDeterminantCoefficient (i.val + 513) +
      Determinant.lowerDeterminantCoefficient (511 - i.val))

/-- Integer power coefficients obtained by transforming the lower determinant weights
using the cached first-kind Chebyshev rows of degrees zero through 512. -/
def lowerChebPolynomial : List ℤ :=
  IntegerCoefficients.chebyshevTransform FirstKind512.tree.get 512
    lowerChebWeight

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
