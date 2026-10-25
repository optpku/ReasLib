import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2aaeec654a46f3cbed42a32f






                                                                               

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                              
                                                            

noncomputable abbrev recovered_0 (C : Set E) : E → EReal :=
  fun x ↦ support_function C (toDualMap ℝ E x)

                                                               

example : @recovered_0 = (by first | exact @_root_.SupportFunction.support_function_primal | (apply _root_.SupportFunction.support_function_primal <;> assumption) | (intros; apply _root_.SupportFunction.support_function_primal <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev support_function_primal_lemma_2_7 := @recovered_0
local notation "σ[" C "]" => support_function_primal_lemma_2_7 C

                                                                                          
                                                                            
                                                                

@[simp] theorem recovered_1 (C : Set E) (x : E) :
    σ[C] x = support_function C (toDualMap ℝ E x) := by
  first
  | exact _root_.SupportFunction.support_function_primal_apply
  | exact _root_.SupportFunction.support_function_primal_apply (C := C) (x := x)
  | solve | apply _root_.SupportFunction.support_function_primal_apply <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_primal_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (C : Set E) (x : E) :
    σ[C] x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) := by
  first
  | exact _root_.SupportFunction.support_function_eq_sSup
  | exact _root_.SupportFunction.support_function_eq_sSup (C := C) (x := x)
  | solve | apply _root_.SupportFunction.support_function_eq_sSup <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_eq_sSup <;> assumption

#print axioms recovered_2

lemma recovered_3 (A : Set E) :
    σ[A] = σ[closure A] := by
  first
  | exact _root_.SupportFunction.support_function_eq_support_function_closure
  | exact _root_.SupportFunction.support_function_eq_support_function_closure (A := A)
  | solve | apply _root_.SupportFunction.support_function_eq_support_function_closure <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_eq_support_function_closure <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (A : Set E) (x : E) :
    σ[closure A] x = σ[A] x := by
  first
  | exact _root_.SupportFunction.support_function_closure_apply
  | exact _root_.SupportFunction.support_function_closure_apply (A := A) (x := x)
  | solve | apply _root_.SupportFunction.support_function_closure_apply <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_closure_apply <;> assumption

#print axioms recovered_4

lemma recovered_5 (A : Set E) :
    σ[A] = σ[convexHull ℝ A] := by
  first
  | exact _root_.SupportFunction.support_function_eq_support_function_convexHull
  | exact _root_.SupportFunction.support_function_eq_support_function_convexHull (A := A)
  | solve | apply _root_.SupportFunction.support_function_eq_support_function_convexHull <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_eq_support_function_convexHull <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (A : Set E) (x : E) :
    σ[convexHull ℝ A] x = σ[A] x := by
  first
  | exact _root_.SupportFunction.support_function_convexHull_apply
  | exact _root_.SupportFunction.support_function_convexHull_apply (A := A) (x := x)
  | solve | apply _root_.SupportFunction.support_function_convexHull_apply <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_convexHull_apply <;> assumption

#print axioms recovered_6
end



end Recovery_F_2aaeec654a46f3cbed42a32f
