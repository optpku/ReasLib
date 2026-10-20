import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.SubdifferentialExistence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_18d8d96f11f4b1d5e04ad896




                                                                               

universe u

open Bornology
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (f : E → EReal) (X : Set E)

                                                                                                  
                                                                                                 
                                                                                          
                                                                                             
                                                                                      
                                                                                             
                                                                                    
                                                                                               
                                     
recall effective_domain
recall is_convex_function
recall strongDualSubdifferential

open Metric

                                                                                   
                               

lemma recovered_0
    (hconvex : is_convex_function f) {x : E} (hx : x ∈ interior (effective_domain f)) :
    Set.Nonempty (∂ₛ f(x)) := by
  first
  | exact _root_.strongDualSubdifferential_nonempty_at_interior_point
  | exact _root_.strongDualSubdifferential_nonempty_at_interior_point (hconvex := hconvex) (x := x) (hx := hx)
  | solve | apply _root_.strongDualSubdifferential_nonempty_at_interior_point <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_nonempty_at_interior_point <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                              
                                             

lemma recovered_1
    (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥) {U : Set E}
    (hU_open : IsOpen U) (hU_closure_subset : closure U ⊆ interior (effective_domain f))
    {L : NNReal} (hLip : LipschitzOnWith L (fun y ↦ (f y).toReal) (closure U)) :
    ∀ ⦃x : E⦄, x ∈ U → ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) L := by
  first
  | exact _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure
  | exact _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure (h_ne_bot := h_ne_bot) (U := U) (hU_open := hU_open) (hU_closure_subset := hU_closure_subset) (L := L) (hLip := hLip)
  | solve | apply _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure <;> assumption

#print axioms recovered_1

theorem recovered_2
    (hconvex : is_convex_function f) (hX_nonempty : X.Nonempty)
    (hX_subset : X ⊆ interior (effective_domain f)) :
    Set.Nonempty (⋃ x ∈ X, ∂ₛ f(x)) := by
  first
  | exact _root_.subdifferential_biUnion_nonempty_of_nonempty_subset_interior
  | exact _root_.subdifferential_biUnion_nonempty_of_nonempty_subset_interior (hconvex := hconvex) (hX_nonempty := hX_nonempty) (hX_subset := hX_subset)
  | solve | apply _root_.subdifferential_biUnion_nonempty_of_nonempty_subset_interior <;> assumption
  | solve | symm; apply _root_.subdifferential_biUnion_nonempty_of_nonempty_subset_interior <;> assumption

#print axioms recovered_2

theorem recovered_3
    (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥) (hconvex : is_convex_function f)
    (hX_compact : IsCompact X) (hX_subset : X ⊆ interior (effective_domain f)) :
    IsBounded (⋃ x ∈ X, ∂ₛ f(x)) := by
  first
  | exact _root_.subdifferential_biUnion_isBounded_of_isCompact_subset_interior
  | exact _root_.subdifferential_biUnion_isBounded_of_isCompact_subset_interior (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hX_compact := hX_compact) (hX_subset := hX_subset)
  | solve | apply _root_.subdifferential_biUnion_isBounded_of_isCompact_subset_interior <;> assumption
  | solve | symm; apply _root_.subdifferential_biUnion_isBounded_of_isCompact_subset_interior <;> assumption

#print axioms recovered_3
end



end Recovery_F_18d8d96f11f4b1d5e04ad896
