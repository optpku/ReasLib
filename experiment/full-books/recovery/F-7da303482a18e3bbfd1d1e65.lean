import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Normed.Dual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7da303482a18e3bbfd1d1e65






                                                                               

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

  
                                                                                              
                                                                                                 
                                                                                                   
                                                                           
                                                                                                   
                                                                               
  
recall effective_domain
recall is_convex_function
recall subdifferential
recall strongDualSubdifferential
recall subdifferential_nonempty_at_relativeInterior_point
recall convexOn_toReal_of_is_convex_function
recall dualNorm
recall dualNorm_eq_toContinuousLinearMap_norm
recall exists_dualNorm_eq_apply

                                                                                               
                                        

lemma recovered_0 (g : StrongDual ℝ E) :
    dualNorm ((g : Module.Dual ℝ E)) = ‖g‖ := by
  first
  | exact _root_.dualNorm_coeStrongDual_eq_norm
  | exact _root_.dualNorm_coeStrongDual_eq_norm (g := g)
  | solve | apply _root_.dualNorm_coeStrongDual_eq_norm <;> assumption
  | solve | symm; apply _root_.dualNorm_coeStrongDual_eq_norm <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                          
                                                   

lemma recovered_1
    (f : E → EReal) (x y : E) (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    g (y - x) ≤ (f y).toReal - (f x).toReal := by
  first
  | exact _root_.subgradient_eval_le_toReal_sub
  | exact _root_.subgradient_eval_le_toReal_sub (f := f) (x := x) (y := y) (h_ne_bot := h_ne_bot) (hx := hx) (hy := hy) (g := g) (hg := hg)
  | solve | apply _root_.subgradient_eval_le_toReal_sub <;> assumption
  | solve | symm; apply _root_.subgradient_eval_le_toReal_sub <;> assumption

#print axioms recovered_1
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                             
                                      

lemma recovered_2
    (f : E → EReal) {s : Set E} {L : NNReal}
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x := by
  first
  | exact _root_.abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
  | exact _root_.abs_toReal_sub_le_mul_dist_of_lipschitzOnWith (f := f) (s := s) (L := L) (hLip := hLip) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.abs_toReal_sub_le_mul_dist_of_lipschitzOnWith <;> assumption
  | solve | symm; apply _root_.abs_toReal_sub_le_mul_dist_of_lipschitzOnWith <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    (hdom : Metric.closedBall x r ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun y ↦ (f y).toReal) (Metric.closedBall x r))
    {g : StrongDual ℝ E} (hg : g ∈ ∂ₛf(x)) :
    g ∈ Metric.closedBall (0 : StrongDual ℝ E) L := by
  first
  | exact _root_.mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith
  | exact _root_.mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith (f := f) (x := x) (h_ne_bot := h_ne_bot) (r := r) (hr_pos := hr_pos) (L := L) (hdom := hdom) (hLip := hLip) (g := g) (hg := hg)
  | solve | apply _root_.mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith <;> assumption
  | solve | symm; apply _root_.mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    (∂ f(x)).Nonempty := by
  first
  | exact _root_.subdifferential_nonempty_at_interior_point
  | exact _root_.subdifferential_nonempty_at_interior_point (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_nonempty_at_interior_point <;> assumption
  | solve | symm; apply _root_.subdifferential_nonempty_at_interior_point <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    IsBounded (∂ₛ f(x)) := by
  first
  | exact _root_.subdifferential_bounded_at_interior_point
  | exact _root_.subdifferential_bounded_at_interior_point (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_bounded_at_interior_point <;> assumption
  | solve | symm; apply _root_.subdifferential_bounded_at_interior_point <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    ∃ R : ℝ, ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) R := by
  first
  | exact _root_.strongDualSubdifferential_subset_closedBall_at_interior_point
  | exact _root_.strongDualSubdifferential_subset_closedBall_at_interior_point (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.strongDualSubdifferential_subset_closedBall_at_interior_point <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_subset_closedBall_at_interior_point <;> assumption

#print axioms recovered_6
end



end Recovery_F_7da303482a18e3bbfd1d1e65
