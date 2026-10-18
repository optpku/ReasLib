module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u v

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

section

open scoped BigOperators

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type v}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/-- The coordinatewise pairing functional of a finite family of linear functionals, defined by
summing the factor functionals against the coordinate projections. -/
public def piDualPairing
    (v : ∀ i, Module.Dual ℝ (E i)) : Module.Dual ℝ (∀ i, E i) :=
  ∑ i, (v i).comp (LinearMap.proj i)

/-- Evaluation of the coordinatewise pairing functional is the coordinatewise sum of the factor
functionals. -/
@[simp] public theorem piDualPairing_apply
    (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    piDualPairing v u = ∑ i, v i (u i) := by
  simp [piDualPairing]

end
