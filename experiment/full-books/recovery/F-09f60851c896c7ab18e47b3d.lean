import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Corollary_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_09f60851c896c7ab18e47b3d










                                                                               

universe u

noncomputable section

open Set Filter EuclideanGeometry

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

recall IsProperExtendedRealFunction
recall is_convex_function
recall proximal_objective
recall mem_proximal_mapping_iff

                                                                                               
                                                                                           
                                            

                                                                    
                                                         
                                                                              
                                                                                     

                                                                                              
                                                                                                  
                                                                                                   
                              

                                                                               
                                                                                           
                                                                                           
                                                                                      
                                                                                            
             
                                                                                                
                                                                    

private theorem recovered_0
    {f : E → EReal} (hf_closed : LowerSemicontinuous f) (x : E) :
    LowerSemicontinuous (proximal_objective f x) := by
  first
  | exact _root_.lowerSemicontinuous_proximal_objective
  | exact _root_.lowerSemicontinuous_proximal_objective (f := f) (hf_closed := hf_closed) (x := x)
  | solve | apply _root_.lowerSemicontinuous_proximal_objective <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_proximal_objective <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x : E) :
    IsCoerciveExtendedRealFunction (proximal_objective f x) := by
  first
  | exact _root_.proximal_objective_coercive_of_proper_convex
  | exact _root_.proximal_objective_coercive_of_proper_convex (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.proximal_objective_coercive_of_proper_convex <;> assumption
  | solve | symm; apply _root_.proximal_objective_coercive_of_proper_convex <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x y z : E)
    (hy : y ∈ prox[f] x) (hz : z ∈ prox[f] x) : y = z := by
  first
  | exact _root_.eq_of_mem_proximal_mapping_of_mem_proximal_mapping
  | exact _root_.eq_of_mem_proximal_mapping_of_mem_proximal_mapping (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (y := y) (z := z) (hy := hy) (hz := hz)
  | solve | apply _root_.eq_of_mem_proximal_mapping_of_mem_proximal_mapping <;> assumption
  | solve | symm; apply _root_.eq_of_mem_proximal_mapping_of_mem_proximal_mapping <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∃ y : E, prox[f] x = {y} := by
  first
  | exact _root_.prox_eq_singleton_of_proper_closed_convex
  | exact _root_.prox_eq_singleton_of_proper_closed_convex (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.prox_eq_singleton_of_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_of_proper_closed_convex <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_09f60851c896c7ab18e47b3d
