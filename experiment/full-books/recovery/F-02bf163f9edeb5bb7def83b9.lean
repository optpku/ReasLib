import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_10
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_02bf163f9edeb5bb7def83b9







                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                               
                                                                                             
                                                                                                    
                                                                           
                                                             
                                                                                                   
                                                                                                  
                                                                                                 
                                           

                                                                                              
                                                                                       
                                                                                               
                  
            
                                                                 
                                                                                                  
                                                                                                  
                                    

recall IsProperExtendedRealFunction
recall is_convex_function
recall subdifferential
recall conjugate_function
recall IsMaxOn
recall IsMinOn

                                                                         
                                                

lemma recovered_0
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    y ∈ ∂ f(x) ↔
      IsMaxOn (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
        Set.univ y := by
  first
  | exact _root_.mem_subdifferential_iff_isMaxOn_affine_minus_conjugate
  | exact _root_.mem_subdifferential_iff_isMaxOn_affine_minus_conjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (y := y)
  | solve | apply _root_.mem_subdifferential_iff_isMaxOn_affine_minus_conjugate <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_iff_isMaxOn_affine_minus_conjugate <;> assumption

#print axioms recovered_0

lemma recovered_1
    {X : Type*} (φ : X → EReal) (x : X) :
    IsMaxOn (fun z ↦ -φ z) Set.univ x ↔ IsMinOn φ Set.univ x := by
  first
  | exact _root_.isMaxOn_univ_neg_iff_isMinOn_univ
  | exact _root_.isMaxOn_univ_neg_iff_isMinOn_univ (X := X) (φ := φ) (x := x)
  | solve | apply _root_.isMaxOn_univ_neg_iff_isMinOn_univ <;> assumption
  | solve | symm; apply _root_.isMaxOn_univ_neg_iff_isMinOn_univ <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∂ f(x) =
      {y | IsMaxOn (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
        Set.univ y} := by
  first
  | exact _root_.subdifferential_eq_argmax_affine_minus_conjugate
  | exact _root_.subdifferential_eq_argmax_affine_minus_conjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.subdifferential_eq_argmax_affine_minus_conjugate <;> assumption
  | solve | symm; apply _root_.subdifferential_eq_argmax_affine_minus_conjugate <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∂ f(0) =
      {y | IsMinOn (conjugate_function f) Set.univ y} := by
  first
  | exact _root_.subdifferential_zero_eq_argmin_conjugate
  | exact _root_.subdifferential_zero_eq_argmin_conjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.subdifferential_zero_eq_argmin_conjugate <;> assumption
  | solve | symm; apply _root_.subdifferential_zero_eq_argmin_conjugate <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (y : Module.Dual ℝ E) :
    ∂ (conjugate_function f)(y) =
      (Module.Dual.eval ℝ E) ''
        {x | IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x} := by
  first
  | exact _root_.subdifferential_conjugate_eq_eval_image_argmax_affine_minus
  | exact _root_.subdifferential_conjugate_eq_eval_image_argmax_affine_minus (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (y := y)
  | solve | apply _root_.subdifferential_conjugate_eq_eval_image_argmax_affine_minus <;> assumption
  | solve | symm; apply _root_.subdifferential_conjugate_eq_eval_image_argmax_affine_minus <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (y : Module.Dual ℝ E) (x : E) :
    Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) ↔
      IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x := by
  first
  | exact _root_.eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus
  | exact _root_.eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (y := y) (x := x)
  | solve | apply _root_.eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus <;> assumption
  | solve | symm; apply _root_.eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∂ (conjugate_function f)(0) =
      (Module.Dual.eval ℝ E) '' {x | IsMinOn f Set.univ x} := by
  first
  | exact _root_.subdifferential_conjugate_zero_eq_eval_image_argmin
  | exact _root_.subdifferential_conjugate_zero_eq_eval_image_argmin (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.subdifferential_conjugate_zero_eq_eval_image_argmin <;> assumption
  | solve | symm; apply _root_.subdifferential_conjugate_zero_eq_eval_image_argmin <;> assumption

#print axioms recovered_6
end



end Recovery_F_02bf163f9edeb5bb7def83b9
