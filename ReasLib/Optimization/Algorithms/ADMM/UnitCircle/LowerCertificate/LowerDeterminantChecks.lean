/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

/-!
# Exact checks of lower determinant Laurent coefficients

The determinant coefficients are obtained by convolving the fixed diagonal with the
lower second diagonal and subtracting the convolution for the squared cross term.
Kernel computations verify that the stored integer numerators agree with this
formula on the three index blocks 160–167, 328–335, and 1000–1007.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators at indices 160 through 167
agree with the direct determinant convolution of the fixed diagonal, lower second-diagonal,
and lower cross coefficient lookups. -/
theorem lowerCheck020 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (160 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (160 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint Laurent numerators at indices 328
through 335 agree with the direct determinant convolution of the fixed diagonal, lower
second-diagonal, and lower cross coefficient lookups. -/
theorem lowerDeterminantCoefficientCheck328To335 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (328 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (328 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored lower-endpoint integer Laurent numerators at
indices 1000 through 1007 agree exactly with the direct determinant convolution of the fixed
diagonal, lower second-diagonal, and lower cross coefficient lookups. -/
theorem lowerDeterminantCoefficientCheck1000To1007 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (1000 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (1000 + i.val)) = true := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Determinant
