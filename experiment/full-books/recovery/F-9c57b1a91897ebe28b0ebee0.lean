import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import ReasLib.Analysis.Convex.Lipschitz
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9c57b1a91897ebe28b0ebee0



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

recall convexOn_toReal_of_is_convex_function
recall ConvexOn.locallyLipschitzOn_interior
recall LocallyLipschitzOn.exists_lipschitzOnWith_of_compact

                                                                                                 
                                                                                                
                                                                                      
                                                                                               
                                                                     
                                                                              

theorem recovered_0
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.convex_function_toReal_locallyLipschitzOn_interior
  | exact _root_.convex_function_toReal_locallyLipschitzOn_interior (f := f) (hf := hf) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.convex_function_toReal_locallyLipschitzOn_interior <;> assumption
  | solve | symm; apply _root_.convex_function_toReal_locallyLipschitzOn_interior <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (x0 : E) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L : NNReal,
      Metric.closedBall x0 ε ⊆ interior (effective_domain f) ∧
      LipschitzOnWith L (fun x ↦ (f x).toReal) (Metric.closedBall x0 ε) := by
  first
  | exact _root_.exists_closedBall_lipschitzOnWith_toReal_of_mem_interior
  | exact _root_.exists_closedBall_lipschitzOnWith_toReal_of_mem_interior (f := f) (x0 := x0) (hf := hf) (h_ne_bot := h_ne_bot) (hx0 := hx0)
  | solve | apply _root_.exists_closedBall_lipschitzOnWith_toReal_of_mem_interior <;> assumption
  | solve | symm; apply _root_.exists_closedBall_lipschitzOnWith_toReal_of_mem_interior <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (x0 : E)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L > 0,
      Metric.closedBall x0 ε ⊆ effective_domain f ∧
        ∀ x ∈ Metric.closedBall x0 ε,
          |(f x).toReal - (f x0).toReal| ≤ L * ‖x - x0‖ := by
  first
  | exact _root_.convex_function_exists_closedBall_lipschitz_bound_at_interior_point
  | exact _root_.convex_function_exists_closedBall_lipschitz_bound_at_interior_point (f := f) (hf := hf) (h_ne_bot := h_ne_bot) (x0 := x0) (hx0 := hx0)
  | solve | apply _root_.convex_function_exists_closedBall_lipschitz_bound_at_interior_point <;> assumption
  | solve | symm; apply _root_.convex_function_exists_closedBall_lipschitz_bound_at_interior_point <;> assumption

#print axioms recovered_2
end



end Recovery_F_9c57b1a91897ebe28b0ebee0
