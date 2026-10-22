import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.ProximalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aaccc7de83947b5985bee707





                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                                 
                                                                                                
                                                                                                   
                                                                                                  

                                                                                                
                                                                        
                                 

def recovered_0 (f g : E → EReal) (x : E) (L : PosReal) : Set E :=
  prox[((((1 / L : PosReal) : EReal) • g))]
    (x - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) x)

                                                                                               
                                                                           
                                                                                                  
                                                                

example : @recovered_0 = (by first | exact @_root_.proximal_gradient_step | (apply _root_.proximal_gradient_step <;> assumption) | (intros; apply _root_.proximal_gradient_step <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {f g : E → EReal} {x xNext : E} {L : PosReal} :
    xNext ∈ proximal_gradient_step f g x L ↔
      xNext ∈ prox[((((1 / L : PosReal) : EReal) • g))]
        (x - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) x) := by
  first
  | exact _root_.mem_proximal_gradient_step_iff
  | exact _root_.mem_proximal_gradient_step_iff (f := f) (g := g) (x := x) (xNext := xNext) (L := L)
  | solve | apply _root_.mem_proximal_gradient_step_iff <;> assumption
  | solve | symm; apply _root_.mem_proximal_gradient_step_iff <;> assumption

#print axioms recovered_1

def recovered_2
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → PosReal) : Prop :=
  ∀ k : ℕ,
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k)

                                                            
                                                                        
                                                                                             
                                     

example : @recovered_2 = (by first | exact @_root_.is_proximal_gradient_trajectory | (apply _root_.is_proximal_gradient_trajectory <;> assumption) | (intros; apply _root_.is_proximal_gradient_trajectory <;> assumption)) := rfl
#print axioms recovered_2

theorem recovered_3
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_step
  | exact _root_.is_proximal_gradient_trajectory_step (f := f) (g := g) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_step <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_step <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) := by
  first
  | exact _root_.proximal_gradient_trajectory_mem_interior_effective_domain
  | exact _root_.proximal_gradient_trajectory_mem_interior_effective_domain (f := f) (g := g) (x := x) (L := L) (htraj := htraj) (k := k)
  | solve | apply _root_.proximal_gradient_trajectory_mem_interior_effective_domain <;> assumption
  | solve | symm; apply _root_.proximal_gradient_trajectory_mem_interior_effective_domain <;> assumption

#print axioms recovered_4

def recovered_5
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    interior (effective_domain f) :=
  ⟨x k, proximal_gradient_trajectory_mem_interior_effective_domain htraj k⟩


example : @recovered_5 = (by first | exact @_root_.proximal_gradient_trajectory_iterate | (apply _root_.proximal_gradient_trajectory_iterate <;> assumption) | (intros; apply _root_.proximal_gradient_trajectory_iterate <;> assumption)) := rfl
#print axioms recovered_5
end


end


end Recovery_F_aaccc7de83947b5985bee707
