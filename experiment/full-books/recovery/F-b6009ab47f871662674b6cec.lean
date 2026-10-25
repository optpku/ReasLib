import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.Conjugate.StrongDual
import ReasLib.Analysis.Convex.EffectiveDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6009ab47f871662674b6cec






                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

recall effective_domain
recall conjugate_function

                                                                                             
                                                                                  
                                                                                           
                                                   

                                                                                             
                                                                                        

noncomputable abbrev recovered_0 (f : E → EReal) : StrongDual ℝ E → EReal :=
  fun y ↦ conjugate_function f y

                                                                                                  
                                          

example : @recovered_0 = (by first | exact @_root_.conjugate_function_strongDual | (apply _root_.conjugate_function_strongDual <;> assumption) | (intros; apply _root_.conjugate_function_strongDual <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : E → EReal) (y : StrongDual ℝ E) :
    conjugate_function_strongDual f y = conjugate_function f y := by
  first
  | exact _root_.conjugate_function_strongDual_apply
  | exact _root_.conjugate_function_strongDual_apply (f := f) (y := y)
  | solve | apply _root_.conjugate_function_strongDual_apply <;> assumption
  | solve | symm; apply _root_.conjugate_function_strongDual_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    {f : E → EReal} {y : StrongDual ℝ E} :
    y ∈ effective_domain (conjugate_function_strongDual f) ↔
      conjugate_function_strongDual f y < ⊤ := by
  first
  | exact _root_.mem_effective_domain
  | exact _root_.mem_effective_domain (f := f) (y := y)
  | solve | apply _root_.mem_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_effective_domain <;> assumption

#print axioms recovered_2

theorem recovered_3 (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_strongDual f) ∧
      is_convex_function (conjugate_function_strongDual f) := by
  first
  | exact _root_.conjugateFunctionStrongDual_closedConvex
  | exact _root_.conjugateFunctionStrongDual_closedConvex (f := f)
  | solve | apply _root_.conjugateFunctionStrongDual_closedConvex <;> assumption
  | solve | symm; apply _root_.conjugateFunctionStrongDual_closedConvex <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_b6009ab47f871662674b6cec
