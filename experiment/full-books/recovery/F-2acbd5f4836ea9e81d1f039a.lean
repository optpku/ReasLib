import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_68
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2acbd5f4836ea9e81d1f039a



                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                           

                                                                                         
                                                                                          
                                                                                                 
                                                                                        
                                                                              
                           
                                                        

               
                                                    
                                                 

            
                                                                                                 
                                                      

                                                                                              
                                                                                              
                                           

                                                                                                
                                                                                                
                                                                                        
                                                                        

def recovered_0
    (f g ω : E → EReal) (x : ℕ → E) (L : ℕ → PosReal) : Prop :=
  ∀ k : ℕ,
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      non_euclidean_proximal_gradient_step f g ω (x k) (L k) (x (k + 1))

                                                                                                
                                                

example : @recovered_0 = @_root_.is_non_euclidean_proximal_gradient_trajectory := rfl
#print axioms recovered_0

theorem recovered_1
    {f g ω : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_non_euclidean_proximal_gradient_trajectory f g ω x L) (k : ℕ) :
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      non_euclidean_proximal_gradient_step f g ω (x k) (L k) (x (k + 1)) := by
  first
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_step
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_step (f := f) (g := g) (ω := ω) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_non_euclidean_proximal_gradient_trajectory_step <;> assumption

#print axioms recovered_1

theorem recovered_2
    {f g ω : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_non_euclidean_proximal_gradient_trajectory f g ω x L) (k : ℕ) :
    is_differentiable_at f (x k) := by
  first
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_differentiable_at
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_differentiable_at (f := f) (g := g) (ω := ω) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_non_euclidean_proximal_gradient_trajectory_differentiable_at <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f g ω : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_non_euclidean_proximal_gradient_trajectory f g ω x L) (k : ℕ) :
    x k ∈ effective_domain g ∩ subdifferential_domain ω := by
  first
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_mem_domains
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_mem_domains (f := f) (g := g) (ω := ω) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_non_euclidean_proximal_gradient_trajectory_mem_domains <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f g ω : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_non_euclidean_proximal_gradient_trajectory f g ω x L) (k : ℕ) :
    non_euclidean_proximal_gradient_step f g ω (x k) (L k) (x (k + 1)) := by
  first
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_mem_step
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_mem_step (f := f) (g := g) (ω := ω) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_non_euclidean_proximal_gradient_trajectory_mem_step <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f g ω : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_non_euclidean_proximal_gradient_trajectory f g ω x L) (k : ℕ) :
    IsMinOn
      (mirror_c_update_objective g ω (x k)
        (fderiv ℝ (fun y ↦ (f y).toReal) (x k)) ((L k : ℝ)⁻¹))
      (finite_domain ω) (x (k + 1)) := by
  first
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_isMinOn
  | exact _root_.is_non_euclidean_proximal_gradient_trajectory_isMinOn (f := f) (g := g) (ω := ω) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_non_euclidean_proximal_gradient_trajectory_isMinOn <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_2acbd5f4836ea9e81d1f039a
