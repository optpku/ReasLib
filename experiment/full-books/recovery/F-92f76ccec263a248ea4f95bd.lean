import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_39
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_92f76ccec263a248ea4f95bd



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
variable (f : E → V)

/- Definition 1.39: a linear transformation between real vector spaces is represented in mathlib
by the canonical type of real linear maps `E →ₗ[ℝ] V`. -/
#check (E →ₗ[ℝ] V)

/- The source-facing predicate `IsLinearMap ℝ f` converts to the owner object `E →ₗ[ℝ] V` via
`IsLinearMap.mk'`, and every real linear map induces that predicate via `LinearMap.isLinear`. -/
recall IsLinearMap.mk'
recall LinearMap.isLinear

-- Proof sketch: for the forward direction, expand preservation of a binary linear combination
-- using `IsLinearMap.map_add` together with `IsLinearMap.map_smul`. For the reverse direction,
-- recover additivity from the case `α = β = 1` and recover homogeneity from the case `β = 0`
-- and `y = 0`.
/-  A function between real vector spaces is linear exactly when it preserves every binary real
linear combination. -/

theorem recovered_0 :
    IsLinearMap ℝ f ↔
      ∀ (x y : E) (α β : ℝ),
        f (α • x + β • y) = α • f x + β • f y := by
  first
  | exact _root_.isLinearMap_iff_map_linear_combination
  | solve | apply _root_.isLinearMap_iff_map_linear_combination <;> assumption

#print axioms recovered_0
end



end Recovery_F_92f76ccec263a248ea4f95bd
