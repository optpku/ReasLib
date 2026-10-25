import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.SupportFunction
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bec1482aa1124fa60fe4adae






                                                                               

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                      
                                                                                
                                           

noncomputable abbrev recovered_0 (C : Set E) : E → EReal :=
  fun x ↦ support_function C (toDualMap ℝ E x)

                                                               

example : @recovered_0 = (by first | exact @_root_.SupportFunction.support_function_primal | (apply _root_.SupportFunction.support_function_primal <;> assumption) | (intros; apply _root_.SupportFunction.support_function_primal <;> assumption)) := rfl
#print axioms recovered_0

                                                                                        
                                                          
                                                                                                
                                        

@[simp] theorem recovered_1 (C : Set E) (x : E) :
    σ[C] x = support_function C (toDualMap ℝ E x) := by
  first
  | exact _root_.support_function_primal_apply
  | exact _root_.support_function_primal_apply (C := C) (x := x)
  | solve | apply _root_.support_function_primal_apply <;> assumption
  | solve | symm; apply _root_.support_function_primal_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (C : Set E) (x : E) :
    σ[C] x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) := by
  first
  | exact _root_.SupportFunction.support_function_eq_sSup
  | exact _root_.SupportFunction.support_function_eq_sSup (C := C) (x := x)
  | solve | apply _root_.SupportFunction.support_function_eq_sSup <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_eq_sSup <;> assumption

#print axioms recovered_2

lemma recovered_3 (C : Set E) :
    σ[C] = fun x ↦ ⨆ c : C, ((((toDualMap ℝ E c.1) x : ℝ) : EReal)) := by
  first
  | exact _root_.SupportFunction.support_function_primal_eq_iSup
  | exact _root_.SupportFunction.support_function_primal_eq_iSup (C := C)
  | solve | apply _root_.SupportFunction.support_function_primal_eq_iSup <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_primal_eq_iSup <;> assumption

#print axioms recovered_3

lemma recovered_4 (c : E) :
    LowerSemicontinuous (fun x : E ↦ ((((toDualMap ℝ E c) x : ℝ) : EReal))) := by
  first
  | exact _root_.lowerSemicontinuous_ereal_toDualEval
  | exact _root_.lowerSemicontinuous_ereal_toDualEval (c := c)
  | solve | apply _root_.lowerSemicontinuous_ereal_toDualEval <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_ereal_toDualEval <;> assumption

#print axioms recovered_4

lemma recovered_5 (c : E) :
    is_convex_function (fun x : E ↦ ((((toDualMap ℝ E c) x : ℝ) : EReal))) := by
  first
  | exact _root_.isConvexFunction_ereal_toDualEval
  | exact _root_.isConvexFunction_ereal_toDualEval (c := c)
  | solve | apply _root_.isConvexFunction_ereal_toDualEval <;> assumption
  | solve | symm; apply _root_.isConvexFunction_ereal_toDualEval <;> assumption

#print axioms recovered_5

theorem recovered_6 (C : Set E) :
    LowerSemicontinuous (σ[C]) ∧ is_convex_function (σ[C]) := by
  first
  | exact _root_.SupportFunction.support_function_closed_and_convex
  | exact _root_.SupportFunction.support_function_closed_and_convex (C := C)
  | solve | apply _root_.SupportFunction.support_function_closed_and_convex <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_closed_and_convex <;> assumption

#print axioms recovered_6

theorem recovered_7 (C : Set E) :
    LowerSemicontinuous (σ[C]) := by
  first
  | exact _root_.SupportFunction.support_function_lowerSemicontinuous
  | exact _root_.SupportFunction.support_function_lowerSemicontinuous (C := C)
  | solve | apply _root_.SupportFunction.support_function_lowerSemicontinuous <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_lowerSemicontinuous <;> assumption

#print axioms recovered_7

theorem recovered_8 (C : Set E) :
    is_convex_function (σ[C]) := by
  first
  | exact _root_.SupportFunction.support_function_isConvexFunction
  | exact _root_.SupportFunction.support_function_isConvexFunction (C := C)
  | solve | apply _root_.SupportFunction.support_function_isConvexFunction <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_isConvexFunction <;> assumption

#print axioms recovered_8
end



end Recovery_F_bec1482aa1124fa60fe4adae
