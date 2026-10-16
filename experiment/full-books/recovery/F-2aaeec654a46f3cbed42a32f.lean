import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2aaeec654a46f3cbed42a32f






-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Helper for Lemma 2.7: the primal-space support function obtained by evaluating the chapter
owner `support_function` along the Riesz map `toDualMap`. -/

noncomputable abbrev recovered_0 (C : Set E) : E → EReal :=
  fun x ↦ support_function C (toDualMap ℝ E x)

/-  Textbook notation for the primal-space support function. -/

example : @recovered_0 = @_root_.SupportFunction.support_function_primal := rfl
#print axioms recovered_0
noncomputable abbrev support_function_primal_lemma_2_7 := @recovered_0
local notation "σ[" C "]" => support_function_primal_lemma_2_7 C

-- Rewrite the local primal owner back to the chapter owner specialized along `toDualMap`.
/-  Helper for Lemma 2.7: evaluating `σ[C]` at `x` is the same as evaluating
`support_function C` at the dual vector corresponding to `x`. -/

@[simp] theorem recovered_1 (C : Set E) (x : E) :
    σ[C] x = support_function C (toDualMap ℝ E x) := by
  first
  | exact _root_.SupportFunction.support_function_primal_apply
  | exact _root_.SupportFunction.support_function_primal_apply (C := C) (x := x)
  | solve | apply _root_.SupportFunction.support_function_primal_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (C : Set E) (x : E) :
    σ[C] x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) := by
  first
  | exact _root_.SupportFunction.support_function_eq_sSup
  | exact _root_.SupportFunction.support_function_eq_sSup (C := C) (x := x)
  | solve | apply _root_.SupportFunction.support_function_eq_sSup <;> assumption

#print axioms recovered_2

lemma recovered_3 (A : Set E) :
    σ[A] = σ[closure A] := by
  first
  | exact _root_.SupportFunction.support_function_eq_support_function_closure
  | exact _root_.SupportFunction.support_function_eq_support_function_closure (A := A)
  | solve | apply _root_.SupportFunction.support_function_eq_support_function_closure <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (A : Set E) (x : E) :
    σ[closure A] x = σ[A] x := by
  first
  | exact _root_.SupportFunction.support_function_closure_apply
  | exact _root_.SupportFunction.support_function_closure_apply (A := A) (x := x)
  | solve | apply _root_.SupportFunction.support_function_closure_apply <;> assumption

#print axioms recovered_4

lemma recovered_5 (A : Set E) :
    σ[A] = σ[convexHull ℝ A] := by
  first
  | exact _root_.SupportFunction.support_function_eq_support_function_convexHull
  | exact _root_.SupportFunction.support_function_eq_support_function_convexHull (A := A)
  | solve | apply _root_.SupportFunction.support_function_eq_support_function_convexHull <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (A : Set E) (x : E) :
    σ[convexHull ℝ A] x = σ[A] x := by
  first
  | exact _root_.SupportFunction.support_function_convexHull_apply
  | exact _root_.SupportFunction.support_function_convexHull_apply (A := A) (x := x)
  | solve | apply _root_.SupportFunction.support_function_convexHull_apply <;> assumption

#print axioms recovered_6
end



end Recovery_F_2aaeec654a46f3cbed42a32f
