/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerCoercivityFromDeterminants
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantPositivity
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantPositivity
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantCertificate

/-!
# Verified coercivity at the refined lower ADMM factor

At the two endpoints of the test interval, the determinant polynomials agree
with the shifted minors of the supply symbol on the unit circle. The real part
of a unit complex number lies in `[-1, 1]`, so the verified polynomial positivity
bounds apply to those minors. The resulting certificate supplies a uniform
positive coercivity margin on an interval extending past the refined lower factor.
-/

public section

namespace ADMM.RefinedEndpoint

open UnitCircle.LowerCertificate

/-- The exact lower-circle certificate supplies a uniform coercivity margin through
a positive extension of the refined lower factor. -/
theorem hasLowerCoercivityCertificate : HasLowerCoercivityCertificate := by
  apply hasLowerCoercivityCertificate_of_determinants
  · intro z hz
    have hx : z.re ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (by simpa only [hz] using Complex.abs_re_le_norm z)
    have h := Coverage.startDeterminant_positive hx
    rw [DeterminantPolynomial.startCertificate_eq_shiftedMinor hz] at h
    exact h
  · intro z hz
    have hx : z.re ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (by simpa only [hz] using Complex.abs_re_le_norm z)
    have h := Coverage.lowerDeterminant_positive hx
    rw [DeterminantPolynomial.lowerCertificate_eq_shiftedMinor hz] at h
    exact h

end ADMM.RefinedEndpoint
