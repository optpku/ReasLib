import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import Mathlib.Analysis.Convex.Deriv
import ReasLib.Analysis.Calculus.DirectionalDerivative
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.FiniteDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c8cb65048b6a9a930a6a428b







                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                  
                                                             
                                                                                           
                                                                                              
                                                                                              
                                                                                                  
                                                                                           
                                                                                                
                        
                                                                                           
                                                                                         
                                                                                               
recall effective_domain
recall finite_domain
recall is_convex_function
recall directional_derivative

                                                                                           
                  
                                                                                                 
                                                            
                                                                                              
                                               
                                                                                             
                                                                 

lemma recovered_0
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    ∀ y : E, f y ≠ ⊥ := by
  first
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.valueNeBotOfMemInteriorFiniteDomain <;> assumption
  | solve | symm; apply _root_.valueNeBotOfMemInteriorFiniteDomain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (x d : E) (hx : x ∈ interior (finite_domain f))
    {ℓ : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • d)).toReal) ℓ (Set.Ioi 0) 0) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  first
  | exact _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi
  | exact _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi (f := f) (x := x) (d := d) (hx := hx) (ℓ := ℓ) (hd := hd)
  | solve | apply _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi <;> assumption
  | solve | symm; apply _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  first
  | exact _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain
  | exact _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain (f := f) (x := x) (y := y) (hconvex := hconvex) (hx := hx) (hy := hy)
  | solve | apply _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain <;> assumption
  | solve | symm; apply _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  first
  | exact _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain
  | exact _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain (f := f) (x := x) (y := y) (hconvex := hconvex) (h_ne_bot := h_ne_bot) (hx := hx) (hy := hy)
  | solve | apply _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain <;> assumption

#print axioms recovered_3
end



end Recovery_F_c8cb65048b6a9a930a6a428b
