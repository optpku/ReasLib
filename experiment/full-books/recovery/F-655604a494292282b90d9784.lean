import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.LinearMapFiniteDimensionalNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import ReasLib.Analysis.Normed.LinearMap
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

                                                                                                 
                                             

instance recovered_0 : Norm (E →ₗ[ℝ] V) where
  norm A := ‖A.toContinuousLinearMap‖

                                                                                               
                                        

example : @LinearMap.recovered_0 = (by first | exact @_root_.LinearMap.instNormFiniteDimensional | (apply _root_.LinearMap.instNormFiniteDimensional <;> assumption) | (intros; apply _root_.LinearMap.instNormFiniteDimensional <;> assumption)) := rfl
#print axioms LinearMap.recovered_0

theorem recovered_1 (A : E →ₗ[ℝ] V) : ‖A‖ = ‖A.toContinuousLinearMap‖ := by
  first
  | exact _root_.LinearMap.norm_def
  | exact _root_.LinearMap.norm_def (A := A)
  | solve | apply _root_.LinearMap.norm_def <;> assumption
  | solve | symm; apply _root_.LinearMap.norm_def <;> assumption

#print axioms LinearMap.recovered_1

@[simp] theorem recovered_2 (A : E →ₗ[ℝ] V) :
    ‖A.toContinuousLinearMap‖ = ‖A‖ := by
  first
  | exact _root_.LinearMap.toContinuousLinearMap_norm
  | exact _root_.LinearMap.toContinuousLinearMap_norm (A := A)
  | solve | apply _root_.LinearMap.toContinuousLinearMap_norm <;> assumption
  | solve | symm; apply _root_.LinearMap.toContinuousLinearMap_norm <;> assumption

#print axioms LinearMap.recovered_2
end

end LinearMap


end


end Recovery_F_655604a494292282b90d9784
