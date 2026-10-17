import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Lemma_4_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_42f316501a3cc1736293196b




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

-- Proof sketch: for fixed `x` and any dual vector `y`, the defining supremum formula for
-- `conjugate_function f y` gives `y x - f x ≤ conjugate_function f y`. Rearranging yields
-- `y x - conjugate_function f y ≤ f x`, and taking the supremum over `y` gives
-- `biconjugate_function f x ≤ f x`.
/-  Lemma 4.1: the biconjugate of an extended-real-valued function is pointwise bounded above by
the original function. -/

theorem recovered_0 (f : E → EReal) (x : E) :
    biconjugate_function f x ≤ f x := by
  first
  | exact _root_.biconjugate_function_apply_le
  | exact _root_.biconjugate_function_apply_le (f := f) (x := x)
  | solve | apply _root_.biconjugate_function_apply_le <;> assumption

#print axioms recovered_0
end



end Recovery_F_42f316501a3cc1736293196b
