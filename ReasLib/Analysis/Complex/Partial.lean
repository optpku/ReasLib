/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Norm

/-!
# Partial reciprocal and division of complex numbers

The partial reciprocal and quotient take values in `Option ℂ`, with
`none` for a zero denominator. For a nonzero denominator, the
reciprocal uses the conjugate divided by the squared norm, and the
returned values agree with field inversion and division.
-/

@[expose] public section

namespace Complex

/-- The partial reciprocal is undefined at zero and otherwise is the conjugate multiplied by
 the inverse square of the norm. -/
noncomputable def reciprocalPartial (z : ℂ) : Option ℂ :=
  if z = 0 then none else some ((((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * star z)

/-- The partial quotient multiplies the numerator by the partial reciprocal of the denominator. -/
noncomputable def quotientPartial (z w : ℂ) : Option ℂ :=
  (reciprocalPartial w).map (fun wInv => z * wInv)

/-- The partial reciprocal is undefined at zero. -/
theorem reciprocalPartial_zero : reciprocalPartial 0 = none := by
  simp [reciprocalPartial]

/-- At a nonzero argument the partial reciprocal is the conjugate multiplied by the inverse
 square of the norm. -/
theorem reciprocalPartial_of_ne_zero (z : ℂ) (hz : z ≠ 0) :
    reciprocalPartial z = some ((((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * star z) := by
  simp [reciprocalPartial, hz]

/-- At a nonzero argument the partial reciprocal agrees with the field inverse. -/
theorem reciprocalPartial_eq_some_inv (z : ℂ) (hz : z ≠ 0) :
    reciprocalPartial z = some z⁻¹ := by
  rw [reciprocalPartial_of_ne_zero z hz, Complex.inv_def, Complex.normSq_eq_norm_sq]
  congr 1
  exact mul_comm _ _

/-- A quotient with zero denominator is undefined. -/
theorem quotientPartial_zero (z : ℂ) : quotientPartial z 0 = none := by
  simp [quotientPartial, reciprocalPartial_zero]

/-- At a nonzero denominator the partial quotient agrees with field division. -/
theorem quotientPartial_eq_some_div (z w : ℂ) (hw : w ≠ 0) :
    quotientPartial z w = some (z / w) := by
  simp [quotientPartial, reciprocalPartial_eq_some_inv w hw, div_eq_mul_inv]

end Complex
