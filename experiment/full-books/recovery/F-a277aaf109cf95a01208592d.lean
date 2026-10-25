import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate.Affine
import ReasLib.Data.EReal.Supremum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a277aaf109cf95a01208592d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

universe u v

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

                                                                                      
                                                                                                
                                                           

                                                                                           
            

lemma recovered_0 {ι : Sort*} (K : ℝ) (h : ι → EReal) :
    (⨆ i, h i + (K : EReal)) = (⨆ i, h i) + K := by
  first
  | exact _root_.iSup_addRightEReal
  | exact _root_.iSup_addRightEReal (ι := ι) (K := K) (h := h)
  | solve | apply _root_.iSup_addRightEReal <;> assumption
  | solve | symm; apply _root_.iSup_addRightEReal <;> assumption

#print axioms recovered_0
alias «iSup_addRightEReal» := recovered_0

lemma recovered_1
    (a : V) (A : V ≃ₗ[ℝ] E) (core : E → EReal) :
    (⨆ x : V, core (A (x - a))) = ⨆ z : E, core z := by
  let e : V ≃ E := (Equiv.subRight a).trans A.toEquiv
                                                                 
  simpa [e] using (Equiv.iSup_comp (g := core) e)
#print axioms recovered_1
alias «affineChangeOfVariables_iSup» := recovered_1

lemma recovered_2
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) (x : V) :
    (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      (((A.dualMap.symm (y - b)) (A (x - a)) : ℝ) : EReal) - f (A (x - a)) +
        ((y a - c - b a : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Affine.0.affineChangeIntegrand_eq_core_addConstant")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Affine.0.affineChangeIntegrand_eq_core_addConstant") (f := f) (A := A) (a := a) (b := b) (y := y) (c := c) (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Affine.0.affineChangeIntegrand_eq_core_addConstant") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Affine.0.affineChangeIntegrand_eq_core_addConstant") <;> assumption

#print axioms recovered_2
alias «affineChangeIntegrand_eq_core_addConstant» := recovered_2

theorem recovered_3
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      fun y ↦
        conjugate_function f (A.dualMap.symm (y - b)) +
          ((y a - c - b a : ℝ) : EReal) := by
  first
  | exact _root_.conjugate_function_affine_change_of_variables
  | exact _root_.conjugate_function_affine_change_of_variables (f := f) (A := A) (a := a) (b := b) (c := c)
  | solve | apply _root_.conjugate_function_affine_change_of_variables <;> assumption
  | solve | symm; apply _root_.conjugate_function_affine_change_of_variables <;> assumption

#print axioms recovered_3
alias «conjugate_function_affine_change_of_variables» := recovered_3

@[simp] theorem recovered_4
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) y =
      conjugate_function f (A.dualMap.symm (y - b)) +
        ((y a - c - b a : ℝ) : EReal) := by
  first
  | exact _root_.conjugate_function_affine_change_of_variables_apply
  | exact _root_.conjugate_function_affine_change_of_variables_apply (f := f) (A := A) (a := a) (b := b) (y := y) (c := c)
  | solve | apply _root_.conjugate_function_affine_change_of_variables_apply <;> assumption
  | solve | symm; apply _root_.conjugate_function_affine_change_of_variables_apply <;> assumption

#print axioms recovered_4
alias «conjugate_function_affine_change_of_variables_apply» := recovered_4
end



end Recovery_F_a277aaf109cf95a01208592d
