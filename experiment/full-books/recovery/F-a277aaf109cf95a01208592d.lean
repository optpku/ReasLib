import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a277aaf109cf95a01208592d



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

/- Theorem 4.4 is `source-facing` in the chapter conjugacy API. Its primitive owner is
`conjugate_function` from Definition 4.1, while the inverse transpose in the textbook formula is
the canonical mathlib dual equivalence `A.dualMap.symm`. -/

/-  Helper for Theorem 4.4: adding a fixed `EReal` constant commutes with taking an indexed
supremum. -/

lemma recovered_0 {ι : Sort*} (K : ℝ) (h : ι → EReal) :
    (⨆ i, h i + (K : EReal)) = (⨆ i, h i) + K := by
  first
  | exact _root_.iSup_addRightEReal
  | exact _root_.iSup_addRightEReal (ι := ι) (K := K) (h := h)
  | solve | apply _root_.iSup_addRightEReal <;> assumption

#print axioms recovered_0

lemma recovered_1
    (a : V) (A : V ≃ₗ[ℝ] E) (core : E → EReal) :
    (⨆ x : V, core (A (x - a))) = ⨆ z : E, core z := by
  first
  | exact _root_.affineChangeOfVariables_iSup
  | exact _root_.affineChangeOfVariables_iSup (a := a) (A := A) (core := core)
  | solve | apply _root_.affineChangeOfVariables_iSup <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) (x : V) :
    (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      (((A.dualMap.symm (y - b)) (A (x - a)) : ℝ) : EReal) - f (A (x - a)) +
        ((y a - c - b a : ℝ) : EReal) := by
  first
  | exact _root_.affineChangeIntegrand_eq_core_addConstant
  | exact _root_.affineChangeIntegrand_eq_core_addConstant (f := f) (A := A) (a := a) (b := b) (y := y) (c := c) (x := x)
  | solve | apply _root_.affineChangeIntegrand_eq_core_addConstant <;> assumption

#print axioms recovered_2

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

#print axioms recovered_3

@[simp] theorem recovered_4
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) y =
      conjugate_function f (A.dualMap.symm (y - b)) +
        ((y a - c - b a : ℝ) : EReal) := by
  first
  | exact _root_.conjugate_function_affine_change_of_variables_apply
  | exact _root_.conjugate_function_affine_change_of_variables_apply (f := f) (A := A) (a := a) (b := b) (y := y) (c := c)
  | solve | apply _root_.conjugate_function_affine_change_of_variables_apply <;> assumption

#print axioms recovered_4
end



end Recovery_F_a277aaf109cf95a01208592d
