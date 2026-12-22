/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.IntLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentNumerators

/-! The convolution identity and the Chebyshev expansion use the same dense
Laurent polynomial for each endpoint. -/

@[expose] public section
namespace ADMM.UnitCircle.LowerCertificate.Determinant

open Polynomial.RatLaurent

/-- Dense rational Laurent expression for the start endpoint determinant,
with exponents starting at −512. -/
def startDeterminantLaurent : Laurent :=
  ofIntCoefficients (-512) determinantDenominator startDeterminantNumerators

/-- Dense rational Laurent expression for the lower endpoint determinant,
with exponents starting at −512. -/
def lowerDeterminantLaurent : Laurent :=
  ofIntCoefficients (-512) determinantDenominator lowerDeterminantNumerators

end ADMM.UnitCircle.LowerCertificate.Determinant
