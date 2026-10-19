import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_33
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_27177aa885bb1ea7b63a0e85








                                                                               

open scoped SoftThreshold

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                                              
                                                                                         
                                                                                            
                                                                                            
                                                                                                
                                                                                           
                                                                                           
                                                                           
                                                                                                
                                      

                                                                                              
                    

def recovered_0 (α : ℝ) : Set E :=
  {x | ‖x‖₁ ≤ α}

                                                                         

example : @recovered_0 = @_root_.l1ClosedBall := rfl
#print axioms recovered_0

local notation "F" => fun y : E ↦ ((‖y‖₁ : ℝ) : EReal)

                                                                                   
              
                                                                                                 
            

@[simp] theorem recovered_1 (α : ℝ) (x : E) :
    x ∈ B₁[α] ↔ ‖x‖₁ ≤ α := by
  first
  | exact _root_.mem_l1ClosedBall_iff
  | exact _root_.mem_l1ClosedBall_iff (α := α) (x := x)
  | solve | apply _root_.mem_l1ClosedBall_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 (α : ℝ) :
    B₁[α] = F ⁻¹' Set.Iic (α : EReal) := by
  first
  | exact _root_.l1ClosedBall_eq_sublevel_euclidean_l1_norm
  | exact _root_.l1ClosedBall_eq_sublevel_euclidean_l1_norm (α := α)
  | solve | apply _root_.l1ClosedBall_eq_sublevel_euclidean_l1_norm <;> assumption

#print axioms recovered_2

lemma recovered_3 :
    IsProperExtendedRealFunction F ∧ LowerSemicontinuous F ∧ is_convex_function F := by
  first
  | exact _root_.euclidean_l1_owner_proper_closed_convex
  | solve | apply _root_.euclidean_l1_owner_proper_closed_convex <;> assumption

#print axioms recovered_3

theorem recovered_4
    (α : ℝ) (x : E) (lam : NNReal) :
    level_set_projection_residual F α x lam =
      ((‖T_[(lam : ℝ)] x‖₁ - α : ℝ) : EReal) := by
  first
  | exact _root_.l1ClosedBallProjectionResidual_eq
  | exact _root_.l1ClosedBallProjectionResidual_eq (α := α) (x := x) (lam := lam)
  | solve | apply _root_.l1ClosedBallProjectionResidual_eq <;> assumption

#print axioms recovered_4

theorem recovered_5
    (α : ℝ) (x : E) :
    Antitone (fun lam : NNReal ↦ ‖T_[(lam : ℝ)] x‖₁ - α) := by
  first
  | exact _root_.l1ClosedBallProjectionResidual_antitone
  | exact _root_.l1ClosedBallProjectionResidual_antitone (α := α) (x := x)
  | solve | apply _root_.l1ClosedBallProjectionResidual_antitone <;> assumption

#print axioms recovered_5

theorem recovered_6
    (α : ℝ) (x : E) (hx : x ∈ B₁[α]) :
    P[B₁[α]] x = {x} := by
  first
  | exact _root_.projection_mapping_l1ClosedBall_eq_singleton_of_mem
  | exact _root_.projection_mapping_l1ClosedBall_eq_singleton_of_mem (α := α) (x := x) (hx := hx)
  | solve | apply _root_.projection_mapping_l1ClosedBall_eq_singleton_of_mem <;> assumption

#print axioms recovered_6

theorem recovered_7
    (α : ℝ) (x : E) (lam : PosReal)
    (hroot : ‖T_[(lam : ℝ)] x‖₁ = α) :
    P[B₁[α]] x = {T_[(lam : ℝ)] x} := by
  first
  | exact _root_.projection_mapping_l1ClosedBall_eq_singleton_of_root
  | exact _root_.projection_mapping_l1ClosedBall_eq_singleton_of_root (α := α) (x := x) (lam := lam) (hroot := hroot)
  | solve | apply _root_.projection_mapping_l1ClosedBall_eq_singleton_of_root <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_27177aa885bb1ea7b63a0e85
