import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_67
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_55c1ac99b9dd72c575329abd








                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                        

                                                                       
                                                            
                                                                           

                                                     
                                                                                          
                                
                                  
                                                       

                                                                                           
                                                                                                  
                                                                   
                                                                                               
                                                                                                 
                                                                 

                                                                                            
                                                                                                 
        

                                                                                    
                                                                                                
                                                                                              
                                                                                              
                                                         


instance non_euclidean_proximal_gradient_step.recovered_1
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    : Subsingleton (non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :=
  inferInstance

                                                                                        
                                                                                        
                                                                        

example : @non_euclidean_proximal_gradient_step.recovered_1 = @_root_.non_euclidean_proximal_gradient_step.instSubsingleton := rfl
#print axioms non_euclidean_proximal_gradient_step.recovered_1

@[simp] theorem recovered_2
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal} :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      is_differentiable_at f xk ∧
      xNext ∈ finite_domain ω ∧
      IsMinOn
        (mirror_c_update_objective g ω xk
          (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
        (finite_domain ω) xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff
  | exact _root_.non_euclidean_proximal_gradient_step_iff (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff <;> assumption

#print axioms recovered_2

theorem non_euclidean_proximal_gradient_step.recovered_3
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    is_differentiable_at f xk := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step.differentiable_at
  | exact _root_.non_euclidean_proximal_gradient_step.differentiable_at (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hstep := hstep)
  | solve | apply _root_.non_euclidean_proximal_gradient_step.differentiable_at <;> assumption

#print axioms non_euclidean_proximal_gradient_step.recovered_3

theorem non_euclidean_proximal_gradient_step.recovered_4
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step.isMinOn
  | exact _root_.non_euclidean_proximal_gradient_step.isMinOn (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hstep := hstep)
  | solve | apply _root_.non_euclidean_proximal_gradient_step.isMinOn <;> assumption

#print axioms non_euclidean_proximal_gradient_step.recovered_4
end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                      

                                                                                              
                                                                                                 
                                               
                                                                                               
                                                                   

                                                                                       
                                                                                                  
                                                                                             
                                                            

                                                             
                                                                    
                                                                                                
                                                                                                 
                                                                                     

omit [CompleteSpace E] in
                                                                                       
                                                                

lemma recovered_5
    {f : E → EReal} {xk : E} (hfxk : is_differentiable_at f xk) :
    f xk = (((f xk).toReal : ℝ) : EReal) := by
  first
  | exact _root_.differentiable_at_value_eq_coe_toReal
  | exact _root_.differentiable_at_value_eq_coe_toReal (f := f) (xk := xk) (hfxk := hfxk)
  | solve | apply _root_.differentiable_at_value_eq_coe_toReal <;> assumption

#print axioms recovered_5

lemma recovered_6
    {f : E → EReal} {xk x : E} (hfxk : is_differentiable_at f xk) :
    fderiv ℝ (fun y ↦ (f y).toReal) xk x =
      inner ℝ (∇ (fun y ↦ (f y).toReal) xk) x := by
  first
  | exact _root_.fderiv_toReal_apply_eq_inner_gradient
  | exact _root_.fderiv_toReal_apply_eq_inner_gradient (f := f) (xk := xk) (x := x) (hfxk := hfxk)
  | solve | apply _root_.fderiv_toReal_apply_eq_inner_gradient <;> assumption

#print axioms recovered_6

def recovered_7
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  secondProxObjective
    (fun x ↦
      ((((Lk : ℝ)⁻¹ * fderiv ℝ (fun y ↦ (f y).toReal) xk x : ℝ) : EReal) +
        (((Lk : ℝ)⁻¹ : EReal) * g x)))
    ω xk

                                                                                             
             

example : @recovered_7 = @_root_.scaled_bregman_objective := rfl
#print axioms recovered_7

@[simp] theorem recovered_8
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal) :
    scaled_bregman_objective f g ω xk Lk x =
      ((((Lk : ℝ)⁻¹ * fderiv ℝ (fun y ↦ (f y).toReal) xk x : ℝ) : EReal) +
        (((Lk : ℝ)⁻¹ : EReal) * g x) +
        ((B[ω] x xk : ℝ) : EReal)) := by
  first
  | exact _root_.scaled_bregman_objective_apply
  | exact _root_.scaled_bregman_objective_apply (f := f) (g := g) (ω := ω) (xk := xk) (x := x) (Lk := Lk)
  | solve | apply _root_.scaled_bregman_objective_apply <;> assumption

#print axioms recovered_8

def recovered_9
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  fun x ↦
    ((f xk +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
      g x) +
      (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal)

                                                                                            
                                          

example : @recovered_9 = @_root_.non_euclidean_textbook_model := rfl
#print axioms recovered_9

@[simp] theorem recovered_10
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal) :
    non_euclidean_textbook_model f g ω xk Lk x =
      ((f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
        g x) +
        (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal) := by
  first
  | exact _root_.non_euclidean_textbook_model_apply
  | exact _root_.non_euclidean_textbook_model_apply (f := f) (g := g) (ω := ω) (xk := xk) (x := x) (Lk := Lk)
  | solve | apply _root_.non_euclidean_textbook_model_apply <;> assumption

#print axioms recovered_10
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
                                                                                               
                                                                  

lemma recovered_11
    {φ ψ : E → EReal} {s : Set E} {z : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ x, φ x = (((a : ℝ) : EReal) * ψ x) + (c : EReal)) :
    IsMinOn φ s z ↔ IsMinOn ψ s z := by
  first
  | exact _root_.isMinOn_iff_of_pos_mul_add_constant
  | exact _root_.isMinOn_iff_of_pos_mul_add_constant (φ := φ) (ψ := ψ) (s := s) (z := z) (a := a) (c := c) (ha := ha) (hobj := hobj)
  | solve | apply _root_.isMinOn_iff_of_pos_mul_add_constant <;> assumption

#print axioms recovered_11

lemma recovered_12
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    non_euclidean_textbook_model f g ω xk Lk x =
      (((f xk).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) xk) xk : ℝ) : EReal) +
        (((Lk : ℝ) : EReal) * scaled_bregman_objective f g ω xk Lk x) := by
  first
  | exact _root_.non_euclidean_model_eq_constant_add_scaled_bregman_objective
  | exact _root_.non_euclidean_model_eq_constant_add_scaled_bregman_objective (f := f) (g := g) (ω := ω) (xk := xk) (x := x) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.non_euclidean_model_eq_constant_add_scaled_bregman_objective <;> assumption

#print axioms recovered_12

lemma recovered_13
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext := by
  first
  | exact _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model
  | exact _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model <;> assumption

#print axioms recovered_13

lemma recovered_14
    (f g ω : E → EReal) (xk y : E) (Lk : PosReal)
    (hy : y ∉ effective_domain g) :
    scaled_bregman_objective f g ω xk Lk y = ⊤ := by
  first
  | exact _root_.scaled_bregman_objective_eq_top_of_not_mem_effective_domain
  | exact _root_.scaled_bregman_objective_eq_top_of_not_mem_effective_domain (f := f) (g := g) (ω := ω) (xk := xk) (y := y) (Lk := Lk) (hy := hy)
  | solve | apply _root_.scaled_bregman_objective_eq_top_of_not_mem_effective_domain <;> assumption

#print axioms recovered_14

lemma recovered_15
    (f g ω : E → EReal) (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g) :
    scaled_bregman_objective f g ω xk Lk xk < ⊤ := by
  first
  | exact _root_.scaled_bregman_objective_lt_top_at_current_iterate
  | exact _root_.scaled_bregman_objective_lt_top_at_current_iterate (f := f) (g := g) (ω := ω) (xk := xk) (Lk := Lk) (hxk := hxk)
  | solve | apply _root_.scaled_bregman_objective_lt_top_at_current_iterate <;> assumption

#print axioms recovered_15
omit [CompleteSpace E] in
                                                                                    
                                                                

lemma recovered_16
    {g ω : E → EReal} (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : E} (hx : x ∈ effective_domain g) :
    x ∈ finite_domain ω := by
  first
  | exact _root_.mem_finite_domain_of_mem_effective_domain
  | exact _root_.mem_finite_domain_of_mem_effective_domain (g := g) (ω := ω) (hω := hω) (x := x) (hx := hx)
  | solve | apply _root_.mem_finite_domain_of_mem_effective_domain <;> assumption

#print axioms recovered_16

lemma recovered_17
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
  | exact _root_.isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hxk := hxk)
  | solve | apply _root_.isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain <;> assumption

#print axioms recovered_17

theorem recovered_18
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext := by
  first
  | exact _root_.isMinOn_mirror_c_update_iff_isMinOn_textbook_model
  | exact _root_.isMinOn_mirror_c_update_iff_isMinOn_textbook_model (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hfxk := hfxk) (hxNext := hxNext)
  | solve | apply _root_.isMinOn_mirror_c_update_iff_isMinOn_textbook_model <;> assumption

#print axioms recovered_18

lemma recovered_19
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ
  | exact _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ <;> assumption

#print axioms recovered_19

theorem recovered_20
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ finite_domain ω ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff_isMinOn_textbook_model
  | exact _root_.non_euclidean_proximal_gradient_step_iff_isMinOn_textbook_model (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff_isMinOn_textbook_model <;> assumption

#print axioms recovered_20

theorem
    recovered_21
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
  | exact _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hfxk := hfxk) (hxk := hxk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ <;> assumption

#print axioms recovered_21

theorem recovered_22
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_argmin
  | exact _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_argmin (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hfxk := hfxk) (hxk := hxk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_argmin <;> assumption

#print axioms recovered_22

theorem non_euclidean_proximal_gradient_step.recovered_23
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    xNext ∈ effective_domain g := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step.mem_effective_domain
  | exact _root_.non_euclidean_proximal_gradient_step.mem_effective_domain (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hxk := hxk) (hstep := hstep)
  | solve | apply _root_.non_euclidean_proximal_gradient_step.mem_effective_domain <;> assumption

#print axioms non_euclidean_proximal_gradient_step.recovered_23

theorem non_euclidean_proximal_gradient_step.recovered_24
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step.isMinOn_textbook_model_univ
  | exact _root_.non_euclidean_proximal_gradient_step.isMinOn_textbook_model_univ (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hxk := hxk) (hstep := hstep)
  | solve | apply _root_.non_euclidean_proximal_gradient_step.isMinOn_textbook_model_univ <;> assumption

#print axioms non_euclidean_proximal_gradient_step.recovered_24

theorem recovered_25
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_univ
  | exact _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_univ (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hfxk := hfxk) (hxk := hxk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff_textbook_model_univ <;> assumption

#print axioms recovered_25

theorem
    recovered_26
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext := by
  first
  | exact _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
  | exact _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk) (hω := hω) (hfxk := hfxk) (hxk := hxk)
  | solve | apply _root_.non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ <;> assumption

#print axioms recovered_26
end


end


end Recovery_F_55c1ac99b9dd72c575329abd
