import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0487824b7ecca461acb731ad





                                                                               

  
                                                                                    

                                                                
                                                                                               
                                        
                                                                                                
                                         
                                                                        
                                                                                             
                                                                           

                                                                                         
                                                                                                 
                                                                                           
                                                                                                
                       

noncomputable section

universe u v

open scoped Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
variable (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
variable (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
variable (hg_closed : ∀ i, LowerSemicontinuous (g i))
variable (hg_convex : ∀ i, is_convex_function (g i))

set_option quotPrecheck false in
local notation "BlockSpace" => ((j : ι) → Ei j)

                                                                                                  
                                                                     

private def recovered_0
    (L : PosReal) (i : ι) (x : BlockSpace) : Ei i :=
  let hscaled := scaled_function_proper_closed_convex_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i) (1 / L)
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((1 / L : PosReal) : EReal) • g i))
      hscaled.1
      hscaled.2.1
      hscaled.2.2
      (x i - (1 / L : ℝ) • block_gradient i x)

                                                                                             
                                                                                  

example (L : PosReal) (i : ι) (x : BlockSpace) :
    recovered_0 g block_gradient hg_proper hg_closed hg_convex L i x =
      _root_.block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x := rfl
#print axioms recovered_0
abbrev block_partial_prox_grad_point_local := @recovered_0

private def recovered_1
    (L : PosReal) (i : ι) (x : BlockSpace) : Ei i :=
  (L : ℝ) • (x i - block_partial_prox_grad_point_local g block_gradient hg_proper hg_closed
    hg_convex L i x)


example (L : PosReal) (i : ι) (x : BlockSpace) :
    recovered_1 g block_gradient hg_proper hg_closed hg_convex L i x =
      _root_.block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x := rfl
#print axioms recovered_1
abbrev block_partial_gradient_mapping_local := @recovered_1








                                                                                      
                                        

theorem recovered_2
    (L : PosReal) (i : ι) (x : BlockSpace) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
      {(T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i} := by
  first
  | exact _root_.block_partial_prox_grad_point_eq_singleton_on_interior
  | exact _root_.block_partial_prox_grad_point_eq_singleton_on_interior (L := L) (i := i) (x := x)
  | solve | apply _root_.block_partial_prox_grad_point_eq_singleton_on_interior <;> assumption

#print axioms recovered_2
abbrev block_partial_prox_grad_point_eq_singleton_on_interior := @recovered_2

@[simp] theorem recovered_3
    (L : PosReal) (i : ι) (x : BlockSpace) :
    (G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      (L : ℝ) •
        (x i -
          (T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i) := by
  first
  | exact _root_.partial_gradient_mapping_apply
  | exact _root_.partial_gradient_mapping_apply (L := L) (i := i) (x := x)
  | solve | apply _root_.partial_gradient_mapping_apply <;> assumption

#print axioms recovered_3
abbrev partial_gradient_mapping_apply := @recovered_3

theorem recovered_4
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : BlockSpace) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
      {x i - (1 / L : ℝ) • block_gradient i x} := by
  first
  | exact _root_.scaled_zero_block_penalty_prox_eq_singleton
  | exact _root_.scaled_zero_block_penalty_prox_eq_singleton (L := L) (i := i) (hgi_zero := hgi_zero) (x := x)
  | solve | apply _root_.scaled_zero_block_penalty_prox_eq_singleton <;> assumption

#print axioms recovered_4
abbrev scaled_zero_block_penalty_prox_eq_singleton := @recovered_4

theorem recovered_5
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : BlockSpace) :
    (T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      x i - (1 / L : ℝ) • block_gradient i x := by
  first
  | exact _root_.block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero
  | exact _root_.block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero (L := L) (i := i) (hgi_zero := hgi_zero) (x := x)
  | solve | apply _root_.block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero <;> assumption

#print axioms recovered_5
abbrev block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero := @recovered_5

theorem recovered_6
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : BlockSpace) :
    (G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      block_gradient i x := by
  first
  | exact _root_.partial_gradient_mapping_apply_eq_block_gradient
  | exact _root_.partial_gradient_mapping_apply_eq_block_gradient (L := L) (i := i) (hgi_zero := hgi_zero) (x := x)
  | solve | apply _root_.partial_gradient_mapping_apply_eq_block_gradient <;> assumption

#print axioms recovered_6
abbrev partial_gradient_mapping_apply_eq_block_gradient_of_block_penalty_eq_zero := @recovered_6

theorem recovered_7
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) :
    (fun x : interior (effective_domain f) ↦
      (G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) (x : BlockSpace) i) =
      fun x : interior (effective_domain f) ↦ block_gradient i (x : BlockSpace) := by
  first
  | exact _root_.partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero
  | exact _root_.partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero (L := L) (i := i) (hgi_zero := hgi_zero)
  | solve | apply _root_.partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero <;> assumption

#print axioms recovered_7
abbrev partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero := @recovered_7
end


end


end Recovery_F_0487824b7ecca461acb731ad
