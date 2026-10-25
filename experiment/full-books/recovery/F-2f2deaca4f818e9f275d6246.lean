import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7
import ReasLib.Analysis.Convex.SubdifferentialExistence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f2deaca4f818e9f275d6246





                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                  
                                                                             
                                                                                   
                                                                                                
                                                                                              
                                                                                               
                                                                                                 
                                                                                   
                                  
recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall intrinsicInterior
recall subdifferential_domain
recall mem_subdifferential_domain
recall intrinsicInterior_nonempty
recall subdifferential_domain_subset_effective_domain

                                                                                            
                                                                                               
                                                                                       
                              
                                                                                                 
                                   

theorem recovered_0
    (f : E → EReal) (hconv : is_convex_function f) (hdom : (effective_domain f).Nonempty) :
    (subdifferential_domain f).Nonempty := by
  first
  | exact _root_.subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty
  | exact _root_.subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty (f := f) (hconv := hconv) (hdom := hdom)
  | solve | apply _root_.subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty <;> assumption
  | solve | symm; apply _root_.subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f) :
    (subdifferential_domain f).Nonempty := by
  first
  | exact _root_.subdifferential_domain_nonempty_of_proper_convex
  | exact _root_.subdifferential_domain_nonempty_of_proper_convex (f := f) (hf := hf) (hconv := hconv)
  | solve | apply _root_.subdifferential_domain_nonempty_of_proper_convex <;> assumption
  | solve | symm; apply _root_.subdifferential_domain_nonempty_of_proper_convex <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hconv : is_convex_function f) (hdom : (effective_domain f).Nonempty) :
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty := by
  first
  | exact _root_.exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty
  | exact _root_.exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty (f := f) (hconv := hconv) (hdom := hdom)
  | solve | apply _root_.exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty <;> assumption
  | solve | symm; apply _root_.exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f) :
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty := by
  first
  | exact _root_.exists_subdifferentiable_point_in_effective_domain_of_proper_convex
  | exact _root_.exists_subdifferentiable_point_in_effective_domain_of_proper_convex (f := f) (hf := hf) (hconv := hconv)
  | solve | apply _root_.exists_subdifferentiable_point_in_effective_domain_of_proper_convex <;> assumption
  | solve | symm; apply _root_.exists_subdifferentiable_point_in_effective_domain_of_proper_convex <;> assumption

#print axioms recovered_3
end



end Recovery_F_2f2deaca4f818e9f275d6246
