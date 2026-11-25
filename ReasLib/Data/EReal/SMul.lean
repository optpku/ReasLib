module

public import Mathlib.Data.EReal.Basic

public section

namespace EReal

/-- The canonical real scalar action on `EReal` multiplies by the coerced real. -/
noncomputable instance instSMulReal : SMul ℝ EReal where
  smul a x := (a : EReal) * x

/-- Scalar multiplication of an extended real by a real is multiplication by its coercion. -/
@[simp] theorem real_smul_def (a : ℝ) (x : EReal) : a • x = (a : EReal) * x :=
  rfl

end EReal
