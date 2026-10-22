import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_23
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2249b334937b735db6647093

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                      
                                                                                            
                                                                                        
                                                                                            
                                                                         
                                                                                                
                                                                                               
               

                                                                                              
                                                                                                
                                                                                  
                                                                                              
                                                                                                
                                                          
recall IsProperExtendedRealFunction
recall is_convex_function
recall infimal_convolution
recall conjugate_function
recall biconjugate_function

                                                                                             
                                                  

lemma recovered_0
    {h₂ : E → ℝ} (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    LowerSemicontinuous h₂.toEReal := by
  first
  | exact _root_.toERealLowerSemicontinuousOfConvexOnUniv
  | exact _root_.toERealLowerSemicontinuousOfConvexOnUniv (h₂ := h₂) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.toERealLowerSemicontinuousOfConvexOnUniv <;> assumption
  | solve | symm; apply _root_.toERealLowerSemicontinuousOfConvexOnUniv <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                               
                                                 

lemma recovered_1
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  first
  | exact _root_.isConvexFunctionAddRealLift
  | exact _root_.isConvexFunctionAddRealLift (h₁ := h₁) (h₂ := h₂) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.isConvexFunctionAddRealLift <;> assumption
  | solve | symm; apply _root_.isConvexFunctionAddRealLift <;> assumption

#print axioms recovered_1

lemma recovered_2
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    LowerSemicontinuous (fun x ↦ h₁ x + h₂.toEReal x) ∧
      is_convex_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  first
  | exact _root_.addRealLiftClosedConvex
  | exact _root_.addRealLiftClosedConvex (h₁ := h₁) (h₂ := h₂) (hh₁_closed := hh₁_closed) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.addRealLiftClosedConvex <;> assumption
  | solve | symm; apply _root_.addRealLiftClosedConvex <;> assumption

#print axioms recovered_2
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in

private lemma recovered_3
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_proper : IsProperExtendedRealFunction h₁) :
    IsProperExtendedRealFunction (fun x ↦ h₁ x + h₂.toEReal x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_23.0.isProperExtendedRealFunction_addRealLift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_23.0.isProperExtendedRealFunction_addRealLift") (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_23.0.isProperExtendedRealFunction_addRealLift") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_23.0.isProperExtendedRealFunction_addRealLift") <;> assumption

#print axioms recovered_3

theorem recovered_4
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    (fun x ↦ h₁ x + h₂.toEReal x) =
      fun x ↦
        conjugate_function
          (conjugate_function h₁ □ conjugate_function h₂.toEReal)
          (Module.Dual.eval ℝ E x) := by
  first
  | exact _root_.proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution
  | exact _root_.proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_closed := hh₁_closed) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution <;> assumption
  | solve | symm; apply _root_.proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution <;> assumption

#print axioms recovered_4

theorem recovered_5
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    (fun x ↦ h₁ x + h₂.toEReal x) = biconjugate_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  first
  | exact _root_.proper_closed_convex_add_real_convex_eq_biconjugate
  | exact _root_.proper_closed_convex_add_real_convex_eq_biconjugate (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_closed := hh₁_closed) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.proper_closed_convex_add_real_convex_eq_biconjugate <;> assumption
  | solve | symm; apply _root_.proper_closed_convex_add_real_convex_eq_biconjugate <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_2249b334937b735db6647093
