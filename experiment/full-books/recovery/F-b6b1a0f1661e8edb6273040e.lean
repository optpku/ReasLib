import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.EReal.Basic
import ReasLib.Analysis.Convex.Function
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6b1a0f1661e8edb6273040e




                                                                               

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

                                                                                     
                                 

def recovered_0 (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

                                                                                      
                        
@[simp]

example : @recovered_0 = (by first | exact @_root_.is_convex_function | (apply _root_.is_convex_function <;> assumption) | (intros; apply _root_.is_convex_function <;> assumption)) := rfl
#print axioms recovered_0

lemma recovered_1 (f : E → EReal) :
    is_convex_function f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  first
  | exact _root_.is_convex_function_iff_convex_real_epigraph
  | exact _root_.is_convex_function_iff_convex_real_epigraph (f := f)
  | solve | apply _root_.is_convex_function_iff_convex_real_epigraph <;> assumption
  | solve | symm; apply _root_.is_convex_function_iff_convex_real_epigraph <;> assumption

#print axioms recovered_1
end



end Recovery_F_b6b1a0f1661e8edb6273040e
