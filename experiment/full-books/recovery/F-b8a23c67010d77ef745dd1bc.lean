import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b8a23c67010d77ef745dd1bc





                                                                               

noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                              
                                                
                                                                                                 
                                                                                     
                                                                                     
                                                                                                   
                                                        

                             
                                               
                           
                                                                                                  
                                                          

                                                                                              
                                                                                                
                                                                                        
                                                                                              
                                                                                             

                                                                                               
                                                                                              
                                                                                         
                                                                                              
                                                        
                                                                  
                                                                                              
                                                                                     

lemma recovered_0
    (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_problem_functional ω xk s t x + (ω x).toReal +
      (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) =
        t * s x + B[ω] x xk := by
  first
  | exact _root_.mirrorCUpdateBregmanRealIdentity
  | exact _root_.mirrorCUpdateBregmanRealIdentity (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  | solve | apply _root_.mirrorCUpdateBregmanRealIdentity <;> assumption

#print axioms recovered_0

theorem recovered_1
    (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) :
    Set.EqOn
      (fun x ↦
        mirror_c_update_objective g ω xk s t x +
          Real.toEReal (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal))
      (fun x ↦
        Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
      (finite_domain ω) := by
  first
  | exact _root_.mirror_c_update_objective_add_constant_eq_bregman_form
  | exact _root_.mirror_c_update_objective_add_constant_eq_bregman_form (g := g) (ω := ω) (xk := xk) (s := s) (t := t)
  | solve | apply _root_.mirror_c_update_objective_add_constant_eq_bregman_form <;> assumption

#print axioms recovered_1

theorem recovered_2
    (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ)
    (hx : x ∈ finite_domain ω) :
    mirror_c_update_objective g ω xk s t x +
      Real.toEReal (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) =
      Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk) := by
  first
  | exact _root_.mirror_c_update_objective_add_constant_eq_bregman_form_apply
  | exact _root_.mirror_c_update_objective_add_constant_eq_bregman_form_apply (g := g) (ω := ω) (xk := xk) (x := x) (s := s) (t := t) (hx := hx)
  | solve | apply _root_.mirror_c_update_objective_add_constant_eq_bregman_form_apply <;> assumption

#print axioms recovered_2

theorem recovered_3
    (g ω : E → EReal) (xk xNext : E) (s : StrongDual ℝ E) (t : ℝ)
    (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn (mirror_c_update_objective g ω xk s t) (finite_domain ω) xNext ↔
      IsMinOn
        (fun x ↦ Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
        (finite_domain ω) xNext := by
  first
  | exact _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
  | exact _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form (g := g) (ω := ω) (xk := xk) (xNext := xNext) (s := s) (t := t) (hxNext := hxNext)
  | solve | apply _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form <;> assumption

#print axioms recovered_3

theorem recovered_4
    (g ω : E → EReal) (xk xNext : E) (s : StrongDual ℝ E) (t : ℝ)
    (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn (mirror_c_update_objective g ω xk s t) (finite_domain ω) xNext ↔
      IsMinOn
        (fun x ↦ Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
        (finite_domain ω) xNext := by
  first
  | exact _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form_of_mem
  | exact _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form_of_mem (g := g) (ω := ω) (xk := xk) (xNext := xNext) (s := s) (t := t) (hxNext := hxNext)
  | solve | apply _root_.isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form_of_mem <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_b8a23c67010d77ef745dd1bc
