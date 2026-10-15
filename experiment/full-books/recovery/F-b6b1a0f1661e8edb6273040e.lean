import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6b1a0f1661e8edb6273040e




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-  Definition 2.6: an extended-real-valued function is convex when its real epigraph
is a convex subset of `E × ℝ`. -/

def recovered_0 (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-  The predicate `is_convex_function` is equivalent to convexity of the real epigraph
`{(x, r) | f x ≤ r}`. -/
@[simp]

example : @recovered_0 = @_root_.is_convex_function := rfl
#print axioms recovered_0

lemma recovered_1 (f : E → EReal) :
    is_convex_function f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  first
  | exact _root_.is_convex_function_iff_convex_real_epigraph
  | solve | apply _root_.is_convex_function_iff_convex_real_epigraph <;> assumption

#print axioms recovered_1
end



end Recovery_F_b6b1a0f1661e8edb6273040e
