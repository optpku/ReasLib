import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a7879e28689f8df8089511d0





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

-- Proof sketch: unfold `subdifferential`, `extendedIndicator`, and `normal_cone`. If `x ∈ S`, then
-- `extendedIndicator S x = 0`, and the subgradient inequality is equivalent to
-- `g (z - x) ≤ 0` for every `z ∈ S`. If `x ∉ S`, then `x ∉ effective_domain (extendedIndicator S)`,
-- so `subdifferential (extendedIndicator S) x = ∅`, and `normal_cone S x` is also empty by
-- definition.
/-  Proposition 3.2: the subdifferential of the indicator function `δ_S` coincides with the normal
cone of `S` at every point. In this bridge formulation, the textbook nonemptiness hypothesis on
`S` is redundant because both sides are empty outside `S`. -/

theorem recovered_0 (S : Set E) (x : E) :
    subdifferential (extendedIndicator S) x = normal_cone S x := by
  first
  | exact _root_.subdifferential_extended_indicator_eq_normal_cone
  | exact _root_.subdifferential_extended_indicator_eq_normal_cone (S := S) (x := x)
  | solve | apply _root_.subdifferential_extended_indicator_eq_normal_cone <;> assumption

#print axioms recovered_0
end



end Recovery_F_a7879e28689f8df8089511d0
