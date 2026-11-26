module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint determinant numerators agree with the direct shifted convolution
on indices 24 through 31 by a bounded kernel computation of the exact coefficients. -/
theorem lowerCheck003 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (24 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (24 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint integer Laurent determinant numerators agree with the direct
shifted convolution at indices 304 through 311 by bounded kernel computation. -/
theorem lowerDeterminantCoefficientCheck304To311 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (304 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (304 + i.val)) = true := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Determinant
