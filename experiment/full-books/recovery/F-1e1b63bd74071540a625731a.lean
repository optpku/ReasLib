import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import ReasLib.Analysis.Calculus.DirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1e1b63bd74071540a625731a




                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → EReal} {x : E}

                                                                                             
                                                                                             
                                                                                                 
                                                                                                
                                                                                      
                                                                                                

                                                                                              
                                                                                                
                                                                                                  
                                                                     
                                                                                               
                                                                                               
                  

theorem recovered_0
    (hx : x ∈ interior (finite_domain f))
    {d : E} {ℓ : ℝ}
    (hd : HasLineDerivAt ℝ (fun y ↦ (f y).toReal) ℓ x d) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  first
  | exact _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt
  | exact _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt (hx := hx) (d := d) (ℓ := ℓ) (hd := hd)
  | solve | apply _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt <;> assumption
  | solve | symm; apply _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt <;> assumption

#print axioms recovered_0

theorem recovered_1
    {g : StrongDual ℝ E}
    (hx : x ∈ interior (finite_domain f))
    (hg : HasFDerivAt (fun y ↦ (f y).toReal) g x) (d : E) :
    directional_derivative f x d = (g d : EReal) := by
  first
  | exact _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt
  | exact _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt (g := g) (hx := hx) (hg := hg) (d := d)
  | solve | apply _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt <;> assumption
  | solve | symm; apply _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt <;> assumption

#print axioms recovered_1
end



end Recovery_F_1e1b63bd74071540a625731a
