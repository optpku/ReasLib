/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerCoercivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalPositivity

/-!
# A determinant criterion for the refined lower ADMM bound

The shared first diagonal entry of the quotient matrices stays positive on
the unit circle after subtracting the prescribed margin. Positivity of the
two shifted endpoint determinants then gives coercivity with that margin
from the classical factor through a positive extension of the refined lower
factor, below two.
-/

public section

namespace ADMM.RefinedEndpoint

open UnitCircle.LowerCertificate UnitCircle.LowerCertificate.Division

/-- Strict positivity of the two shifted endpoint determinants on the unit
circle gives coercivity with the fixed margin `Data.kappa` from the classical
factor through a positive extension of the refined lower factor. The extended
endpoint is strictly below two. -/
theorem hasLowerCoercivityCertificate_of_determinants
    (hStart : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((evaluateLaurent startDiagonalQuotient z).re -
        (ADMM.RefinedEndpoint.Data.kappa : ℝ)) *
        ((evaluateLaurent startSecondQuotient z).re -
          (ADMM.RefinedEndpoint.Data.kappa : ℝ)) -
          Complex.normSq (evaluateLaurent startCrossQuotient z))
    (hLower : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((evaluateLaurent startDiagonalQuotient z).re -
        (ADMM.RefinedEndpoint.Data.kappa : ℝ)) *
        ((evaluateLaurent lowerSecondQuotient z).re -
          (ADMM.RefinedEndpoint.Data.kappa : ℝ)) -
          Complex.normSq (evaluateLaurent lowerCrossQuotient z)) :
    HasLowerCoercivityCertificate := by
  exact hasLowerCoercivityCertificate_of_minors (fun _ hz ↦ startDiagonal_margin_pos hz)
    hStart hLower

end ADMM.RefinedEndpoint
