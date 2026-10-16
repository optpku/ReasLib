import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.EuclideanL1Norm
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e7d3e457af68bd8be028a100



noncomputable section

open WithLp (toLp)
open scoped BigOperators

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

namespace EuclideanSpace

/-  The Euclidean `ℓ¹` norm on a finite product, specializing to `ℝ^n` when `ι = Fin n`. -/

abbrev recovered_0 (x : E) : ℝ :=
  ‖toLp 1 fun i ↦ x i‖

/-  The Euclidean `ℓ¹` norm is the finite sum of the coordinate absolute values. -/

example : @EuclideanSpace.recovered_0 = @_root_.EuclideanSpace.l1Norm := rfl
#print axioms EuclideanSpace.recovered_0
abbrev l1Norm := @EuclideanSpace.recovered_0

@[simp] theorem recovered_1 (x : E) :
    l1Norm x = ∑ i, |x i| := by
  first
  | exact _root_.EuclideanSpace.l1Norm_eq_sum_abs
  | solve | apply _root_.EuclideanSpace.l1Norm_eq_sum_abs <;> assumption

#print axioms EuclideanSpace.recovered_1
end EuclideanSpace

/-  Textbook notation for the Euclidean `ℓ¹` norm on a finite product. -/

end


end


end Recovery_F_e7d3e457af68bd8be028a100
