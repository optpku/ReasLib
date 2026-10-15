import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.LinearMapFiniteDimensionalNorm
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_655604a494292282b90d9784




noncomputable section

universe u v

namespace LinearMap

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-  The canonical operator norm on `E →ₗ[ℝ] V`, induced from the associated continuous linear map
when the domain `E` is finite-dimensional. -/

instance recovered_0 : Norm (E →ₗ[ℝ] V) where
  norm A := ‖A.toContinuousLinearMap‖

/-  On a finite-dimensional real normed space, the norm of a linear map is the operator norm of
its associated continuous linear map. -/

example : @LinearMap.recovered_0 = @_root_.LinearMap.instNormFiniteDimensional := rfl
#print axioms LinearMap.recovered_0

theorem recovered_1 (A : E →ₗ[ℝ] V) : ‖A‖ = ‖A.toContinuousLinearMap‖ := by
  first
  | exact _root_.LinearMap.norm_def
  | solve | apply _root_.LinearMap.norm_def <;> assumption

#print axioms LinearMap.recovered_1

@[simp] theorem recovered_2 (A : E →ₗ[ℝ] V) :
    ‖A.toContinuousLinearMap‖ = ‖A‖ := by
  first
  | exact _root_.LinearMap.toContinuousLinearMap_norm
  | solve | apply _root_.LinearMap.toContinuousLinearMap_norm <;> assumption

#print axioms LinearMap.recovered_2
end

end LinearMap


end


end Recovery_F_655604a494292282b90d9784
