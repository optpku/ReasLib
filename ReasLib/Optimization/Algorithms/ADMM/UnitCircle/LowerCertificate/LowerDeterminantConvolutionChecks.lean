module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 0 through 7. -/
public theorem lowerDeterminantCoefficientCheck0To7 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (0 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (0 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 8 through 15. -/
public theorem lowerDeterminantCoefficientCheck8To15 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (8 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (8 + i.val)) = true := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Determinant
