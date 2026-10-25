import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.StrongDualSubdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6da10abad89cce82febecce



                                                                               

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                 
                                                                                       
                                                                                      
                                                                                                
                                                      

                                                                                       
                                                                                              
                                           
                                                                                               
                                                

private lemma recovered_0
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ∀ y : E, g y ≤ ‖y‖ := by
  first
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm <;> assumption

#print axioms recovered_0

private lemma recovered_1
    {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E))) :
    ∀ y : E, |g y| ≤ ‖y‖ := by
  first
  | exact _root_.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero
  | exact _root_.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero (g := g) (hg := hg)
  | solve | apply _root_.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero <;> assumption
  | solve | symm; apply _root_.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero <;> assumption

#print axioms recovered_1

private lemma recovered_2
    {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) := by
  first
  | exact _root_.mem_strongDualSubdifferential_norm_zero_of_norm_le_one
  | exact _root_.mem_strongDualSubdifferential_norm_zero_of_norm_le_one (g := g) (hg := hg)
  | solve | apply _root_.mem_strongDualSubdifferential_norm_zero_of_norm_le_one <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_norm_zero_of_norm_le_one <;> assumption

#print axioms recovered_2

theorem recovered_3 :
    ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) =
      closedBall (0 : StrongDual ℝ E) 1 := by
  first
  | exact _root_.strongDualSubdifferential_norm_zero_eq_closedBall
  | solve | apply _root_.strongDualSubdifferential_norm_zero_eq_closedBall <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_norm_zero_eq_closedBall <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ‖g‖ ≤ 1 := by
  first
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential_norm_zero_iff <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_norm_zero_iff <;> assumption

#print axioms recovered_4
end



end Recovery_F_b6da10abad89cce82febecce
