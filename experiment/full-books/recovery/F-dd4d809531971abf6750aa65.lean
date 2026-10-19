import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dd4d809531971abf6750aa65

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name










                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                                                
                                                                                                 
                                                                                 

                                                                                             
                                                                                                 
                                                         
                                                                                  
                                                                                                  
                                                                                         
                                                                                            
                                                                                              
                                               
                                                                                              
                     

private theorem recovered_0
    (f : E → EReal) (y : Module.Dual ℝ E) :
    sInf (Set.range fun x : E ↦ f x - (y x : EReal)) = -conjugate_function f y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.erealSInfRangeSubPairingEqNegConjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.erealSInfRangeSubPairingEqNegConjugate") (f := f) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.erealSInfRangeSubPairingEqNegConjugate") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    (h₁ : E → EReal) (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) y =
      -sInf (Set.range fun x : E ↦ h₁ x + Function.toEReal (fun z ↦ h₂ z - y z) x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunctionAddEval_eq_negSInfShifted")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunctionAddEval_eq_negSInfShifted") (h₁ := h₁) (h₂ := h₂) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunctionAddEval_eq_negSInfShifted") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    IsProperExtendedRealFunction (Function.toEReal (fun x ↦ h₂ x - y x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsProper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsProper") (h₂ := h₂) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsProper") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (h₂ : E → ℝ) (hh₂_convex : ConvexOn ℝ Set.univ h₂) (y : Module.Dual ℝ E) :
    is_convex_function (Function.toEReal (fun x ↦ h₂ x - y x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsConvex") (h₂ := h₂) (hh₂_convex := hh₂_convex) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftIsConvex") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (h₂ : E → ℝ) (y z : Module.Dual ℝ E) :
    conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z) =
      conjugate_function h₂.toEReal (y - z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunction_shiftedRealLift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunction_shiftedRealLift") (h₂ := h₂) (y := y) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.conjugateFunction_shiftedRealLift") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    effective_domain (Function.toEReal (fun x ↦ h₂ x - y x)) = Set.univ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftEffectiveDomain_eq_univ")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftEffectiveDomain_eq_univ") (h₂ := h₂) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftEffectiveDomain_eq_univ") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (h₁ : E → EReal) (h₂ : E → ℝ) (y : Module.Dual ℝ E)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) :
    (intrinsicInterior ℝ (effective_domain h₁) ∩
      intrinsicInterior ℝ (effective_domain (Function.toEReal (fun x ↦ h₂ x - y x)))).Nonempty := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftQualification")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftQualification") (h₁ := h₁) (h₂ := h₂) (y := y) (hh₁_proper := hh₁_proper) (hh₁_convex := hh₁_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.shiftedRealLiftQualification") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (y z : Module.Dual ℝ E) :
    fenchel_dual_objective h₁ (Function.toEReal (fun x ↦ h₂ x - y x)) z =
      -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.fenchelDualObjective_shiftedRealLift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.fenchelDualObjective_shiftedRealLift") (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (y := y) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_8.0.fenchelDualObjective_shiftedRealLift") <;> assumption

#print axioms recovered_7

theorem recovered_8
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) =
      conjugate_function h₁ □ conjugate_function h₂.toEReal := by
  first
  | exact _root_.conjugate_function_add_eq_infimal_convolution
  | exact _root_.conjugate_function_add_eq_infimal_convolution (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_convex := hh₁_convex) (hh₂_convex := hh₂_convex)
  | solve | apply _root_.conjugate_function_add_eq_infimal_convolution <;> assumption

#print axioms recovered_8
end



end Recovery_F_dd4d809531971abf6750aa65
