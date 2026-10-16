module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dual norm of a linear functional on a finite-dimensional real normed space, encoded as
the operator norm of the associated continuous linear functional. -/
public noncomputable def dualNorm (y : Module.Dual ℝ E) : ℝ :=
  ‖y.toContinuousLinearMap‖

/-- The dual norm of a linear functional is the operator norm of its associated continuous
linear functional. -/
public theorem dualNorm_eq_toContinuousLinearMap_norm (y : Module.Dual ℝ E) :
    dualNorm y = ‖y.toContinuousLinearMap‖ :=
  by rw [dualNorm]

/-- For a linear functional on a finite-dimensional real normed space, the absolute value of the
pairing `y x` is bounded by `dualNorm y * ‖x‖`. -/
public theorem abs_apply_le_dual_norm_mul_norm (y : Module.Dual ℝ E) (x : E) :
    |y x| ≤ dualNorm y * ‖x‖ := by
  simpa [dualNorm, Real.norm_eq_abs] using y.toContinuousLinearMap.le_opNorm x
