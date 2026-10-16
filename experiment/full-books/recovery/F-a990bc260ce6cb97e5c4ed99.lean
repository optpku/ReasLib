import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_45
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a990bc260ce6cb97e5c4ed99



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

namespace LinearMap

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (A : E →ₗ[ℝ] V)

/- Definition 1.45 is recall-only: for a linear transformation on a finite-dimensional real normed
space, the textbook norm `‖A‖` is the canonical operator norm of the associated continuous linear
map `A.toContinuousLinearMap`. -/
#check (‖A‖ : ℝ)

-- Proof sketch: apply `ContinuousLinearMap.unit_le_opNorm` to the continuous linear map
-- `A.toContinuousLinearMap`; this canonical operator norm is exactly the textbook norm of `A`.
/-  Every vector in the closed unit ball is sent to a vector whose norm is bounded by the norm of
the linear transformation. -/

theorem recovered_0 (A : E →ₗ[ℝ] V) {x : E} (hx : ‖x‖ ≤ 1) : ‖A x‖ ≤ ‖A‖ := by
  first
  | exact _root_.LinearMap.norm_image_le
  | exact _root_.LinearMap.norm_image_le (A := A) (x := x) (hx := hx)
  | solve | apply _root_.LinearMap.norm_image_le <;> assumption

#print axioms LinearMap.recovered_0

theorem recovered_1 (A : E →ₗ[ℝ] V) :
    IsGreatest ((fun x : E ↦ ‖A x‖) '' Metric.closedBall (0 : E) 1) ‖A‖ := by
  first
  | exact _root_.LinearMap.norm_isGreatest_on_closedBall
  | exact _root_.LinearMap.norm_isGreatest_on_closedBall (A := A)
  | solve | apply _root_.LinearMap.norm_isGreatest_on_closedBall <;> assumption

#print axioms LinearMap.recovered_1

theorem recovered_2 (A : E →ₗ[ℝ] V) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖A‖ = ‖A x‖ := by
  first
  | exact _root_.LinearMap.exists_norm_le_one_eq_norm
  | exact _root_.LinearMap.exists_norm_le_one_eq_norm (A := A)
  | solve | apply _root_.LinearMap.exists_norm_le_one_eq_norm <;> assumption

#print axioms LinearMap.recovered_2
end

end LinearMap


end


end Recovery_F_a990bc260ce6cb97e5c4ed99
