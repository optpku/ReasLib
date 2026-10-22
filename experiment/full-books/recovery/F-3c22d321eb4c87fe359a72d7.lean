import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_9
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3c22d321eb4c87fe359a72d7











                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                            
                                                                      
                                                                                              
                                                                                                 
                                                                                                  
                                                                                          
                                                                                              
                

recall is_convex_function
recall infimal_convolution
recall conjugate_function
recall effective_domain
recall biconjugate_function

                                                                                                  
                                                                                              

                                                                                                
                                                                                                 
                                                                                                 
                                                                                             
                                                                                          
                                                             
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                                   
                                        

lemma recovered_0
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    (h₁ □ h₂.toEReal) = (fun x ↦ ((h₁ □ h₂.toEReal) x).toReal).toEReal := by
  first
  | exact _root_.infimalConvolution_eq_toEReal_toReal
  | exact _root_.infimalConvolution_eq_toEReal_toReal (h₁ := h₁) (h₂ := h₂) (hreal := hreal)
  | solve | apply _root_.infimalConvolution_eq_toEReal_toReal <;> assumption
  | solve | symm; apply _root_.infimalConvolution_eq_toEReal_toReal <;> assumption

#print axioms recovered_0

lemma recovered_1
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    LowerSemicontinuous (h₁ □ h₂.toEReal) := by
  first
  | exact _root_.lowerSemicontinuous_infimalConvolution_of_realValued
  | exact _root_.lowerSemicontinuous_infimalConvolution_of_realValued (h₁ := h₁) (h₂ := h₂) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex) (hreal := hreal)
  | solve | apply _root_.lowerSemicontinuous_infimalConvolution_of_realValued <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_infimalConvolution_of_realValued <;> assumption

#print axioms recovered_1

theorem recovered_2
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    (h₁ □ h₂.toEReal) =
      conjugate_function
        (conjugate_function h₁ + conjugate_function h₂.toEReal)
        ∘ Module.evalEquiv ℝ E := by
  first
  | exact _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates
  | exact _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex) (hreal := hreal)
  | solve | apply _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates <;> assumption
  | solve | symm; apply _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates <;> assumption

#print axioms recovered_2

theorem recovered_3
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal))
    (x : E) :
    (h₁ □ h₂.toEReal) x =
      conjugate_function
        (conjugate_function h₁ + conjugate_function h₂.toEReal)
        (Module.Dual.eval ℝ E x) := by
  first
  | exact _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates_apply
  | exact _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates_apply (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex) (hreal := hreal) (x := x)
  | solve | apply _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates_apply <;> assumption
  | solve | symm; apply _root_.infimal_convolution_eq_dual_conjugate_of_sum_conjugates_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_3c22d321eb4c87fe359a72d7
