import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_63
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9a80f2d1c092941d3a821787








                                                                               

noncomputable section

universe u

open scoped Pointwise
open AffineMap

                                                                                                  
                                                                         
                                                                                                 
                 

                               
                             
                                                                
                                                       

                                                                                                  
                                                                                           
                                                                                                  
                                                                       
                                                                                                
                                                                                                
                                                                                            
                                                                                

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → EReal) (μ : PosReal)

                                                                                               
                                

def recovered_0 (x : E) : E → EReal :=
  fun y ↦ f y +
    (((1 / (2 * ((μ + 1 : PosReal) : ℝ)) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal))

                                                                                        
                              

example : @recovered_0 = (by first | exact @_root_.outer_moreau_penalty | (apply _root_.outer_moreau_penalty <;> assumption) | (intros; apply _root_.outer_moreau_penalty <;> assumption)) := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 (x y : E) :
    outer_moreau_penalty (f := f) (μ := μ) x y =
      f y + (((1 / (2 * ((μ + 1 : PosReal) : ℝ)) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
  first
  | exact _root_.outer_moreau_penalty_apply
  | exact _root_.outer_moreau_penalty_apply (x := x) (y := y)
  | solve | apply _root_.outer_moreau_penalty_apply <;> assumption
  | solve | symm; apply _root_.outer_moreau_penalty_apply <;> assumption

#print axioms recovered_1

lemma recovered_2 (g : E → EReal) (c : ℝ) :
    (⨅ y, g y) + (c : EReal) = ⨅ y, g y + c := by
  first
  | exact _root_.iInf_add_real_eq
  | exact _root_.iInf_add_real_eq (g := g) (c := c)
  | solve | apply _root_.iInf_add_real_eq <;> assumption
  | solve | symm; apply _root_.iInf_add_real_eq <;> assumption

#print axioms recovered_2

lemma recovered_3 (x y : E) :
    lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - y =
      ((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) • (x - y) := by
  first
  | exact _root_.lineMap_sub_right_for_moreau
  | exact _root_.lineMap_sub_right_for_moreau (x := x) (y := y)
  | solve | apply _root_.lineMap_sub_right_for_moreau <;> assumption
  | solve | symm; apply _root_.lineMap_sub_right_for_moreau <;> assumption

#print axioms recovered_3

lemma recovered_4 (x y : E) :
    lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - x =
      (1 / (((μ + 1 : PosReal) : ℝ))) • (y - x) := by
  first
  | exact _root_.lineMap_sub_left_for_moreau
  | exact _root_.lineMap_sub_left_for_moreau (x := x) (y := y)
  | solve | apply _root_.lineMap_sub_left_for_moreau <;> assumption
  | solve | symm; apply _root_.lineMap_sub_left_for_moreau <;> assumption

#print axioms recovered_4

lemma recovered_5 (n : ℝ) :
    (1 / (2 * (μ : ℝ))) * (((μ : ℝ) / (((μ + 1 : PosReal) : ℝ)) * n) ^ (2 : ℕ)) +
      (1 / 2 : ℝ) * ((1 / (((μ + 1 : PosReal) : ℝ)) * n) ^ (2 : ℕ)) =
      (1 / (2 * (((μ + 1 : PosReal) : ℝ))) : ℝ) * n ^ (2 : ℕ) := by
  first
  | exact _root_.scaled_square_factor_for_moreau
  | exact _root_.scaled_square_factor_for_moreau (n := n)
  | solve | apply _root_.scaled_square_factor_for_moreau <;> assumption
  | solve | symm; apply _root_.scaled_square_factor_for_moreau <;> assumption

#print axioms recovered_5

lemma recovered_6 (r : ℝ) :
    (1 / (μ : ℝ)) * (((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) * r) -
      (1 / (((μ + 1 : PosReal) : ℝ))) * r = 0 := by
  first
  | exact _root_.cross_factor_for_moreau
  | exact _root_.cross_factor_for_moreau (r := r)
  | solve | apply _root_.cross_factor_for_moreau <;> assumption
  | solve | symm; apply _root_.cross_factor_for_moreau <;> assumption

#print axioms recovered_6

lemma recovered_7 (n : ℝ) :
    (1 / (2 * (μ : ℝ))) * n + (1 / 2 : ℝ) * n =
      ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * n := by
  first
  | exact _root_.residual_factor_for_moreau
  | exact _root_.residual_factor_for_moreau (n := n)
  | solve | apply _root_.residual_factor_for_moreau <;> assumption
  | solve | symm; apply _root_.residual_factor_for_moreau <;> assumption

#print axioms recovered_7

lemma recovered_8 (x y : E) :
    x + (((μ + 1 : PosReal) : ℝ)) •
        (lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - x) = y := by
  first
  | exact _root_.transport_lineMap_eq_of_moreau
  | exact _root_.transport_lineMap_eq_of_moreau (x := x) (y := y)
  | solve | apply _root_.transport_lineMap_eq_of_moreau <;> assumption
  | solve | symm; apply _root_.transport_lineMap_eq_of_moreau <;> assumption

#print axioms recovered_8

lemma recovered_9 (x v y : E) :
    (x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y =
      (((μ + 1 : PosReal) : ℝ)) •
        (v - lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))) := by
  first
  | exact _root_.transport_sub_eq_smul_of_moreau
  | exact _root_.transport_sub_eq_smul_of_moreau (x := x) (v := v) (y := y)
  | solve | apply _root_.transport_sub_eq_smul_of_moreau <;> assumption
  | solve | symm; apply _root_.transport_sub_eq_smul_of_moreau <;> assumption

#print axioms recovered_9

lemma recovered_10 (n : ℝ) :
    (1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ))))) *
        ((((μ + 1 : PosReal) : ℝ) * n) ^ (2 : ℕ)) =
      ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * n ^ (2 : ℕ) := by
  first
  | exact _root_.transported_square_factor_for_moreau
  | exact _root_.transported_square_factor_for_moreau (n := n)
  | solve | apply _root_.transported_square_factor_for_moreau <;> assumption
  | solve | symm; apply _root_.transported_square_factor_for_moreau <;> assumption

#print axioms recovered_10

lemma recovered_11 (x v y : E) :
    (1 / (2 * (μ : ℝ))) * ‖v - y‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) =
      (1 / (2 * (((μ + 1 : PosReal) : ℝ)))) * ‖x - y‖ ^ (2 : ℕ) +
        ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) *
          ‖v - lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.moreau_two_stage_quadratic_eq_completed_square
  | exact _root_.moreau_two_stage_quadratic_eq_completed_square (x := x) (v := v) (y := y)
  | solve | apply _root_.moreau_two_stage_quadratic_eq_completed_square <;> assumption
  | solve | symm; apply _root_.moreau_two_stage_quadratic_eq_completed_square <;> assumption

#print axioms recovered_11

lemma recovered_12 {x u : E} :
    u ∈ prox[((μ : EReal) • f)] x ↔
      IsMinOn (fun v : E ↦ f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))
        Set.univ u := by
  first
  | exact _root_.mem_scaled_prox_iff_isMinOn_moreau_penalty
  | exact _root_.mem_scaled_prox_iff_isMinOn_moreau_penalty (x := x) (u := u)
  | solve | apply _root_.mem_scaled_prox_iff_isMinOn_moreau_penalty <;> assumption
  | solve | symm; apply _root_.mem_scaled_prox_iff_isMinOn_moreau_penalty <;> assumption

#print axioms recovered_12

lemma recovered_13 (x y : E) :
    (((μ + 1 : PosReal) : EReal) • outer_moreau_penalty (f := f) (μ := μ) x) y =
      proximal_objective (((((μ + 1 : PosReal) : ℝ) : EReal) • f)) x y := by
  first
  | exact _root_.scaled_outer_moreau_penalty_eq_scaled_proximal_objective
  | exact _root_.scaled_outer_moreau_penalty_eq_scaled_proximal_objective (x := x) (y := y)
  | solve | apply _root_.scaled_outer_moreau_penalty_eq_scaled_proximal_objective <;> assumption
  | solve | symm; apply _root_.scaled_outer_moreau_penalty_eq_scaled_proximal_objective <;> assumption

#print axioms recovered_13

lemma recovered_14
    (g : E → EReal) (x z : E) (hbot : g z ≠ ⊥) (hz : z ∈ effective_domain g) :
    (proximal_objective g x z).toReal = (g z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.proximal_objective_toReal_eq_on_effective_domain
  | exact _root_.proximal_objective_toReal_eq_on_effective_domain (g := g) (x := x) (z := z) (hbot := hbot) (hz := hz)
  | solve | apply _root_.proximal_objective_toReal_eq_on_effective_domain <;> assumption
  | solve | symm; apply _root_.proximal_objective_toReal_eq_on_effective_domain <;> assumption

#print axioms recovered_14

lemma recovered_15
    (x : E) (a : ℝ) (ha : 0 ≤ a) :
    is_convex_function (fun z : E ↦ (((a * ‖z - x‖ ^ (2 : ℕ) : ℝ) : EReal))) := by
  first
  | exact _root_.translated_quadratic_penalty_is_convex_function
  | exact _root_.translated_quadratic_penalty_is_convex_function (x := x) (a := a) (ha := ha)
  | solve | apply _root_.translated_quadratic_penalty_is_convex_function <;> assumption
  | solve | symm; apply _root_.translated_quadratic_penalty_is_convex_function <;> assumption

#print axioms recovered_15

lemma recovered_16
    (g : E → EReal) (x : E) (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g) :
    IsProperExtendedRealFunction (proximal_objective g x) ∧
      LowerSemicontinuous (proximal_objective g x) ∧
      is_convex_function (proximal_objective g x) := by
  first
  | exact _root_.proximal_objective_proper_closed_convex_of_proper_closed_convex
  | exact _root_.proximal_objective_proper_closed_convex_of_proper_closed_convex (g := g) (x := x) (hg_proper := hg_proper) (hg_closed := hg_closed) (hg_convex := hg_convex)
  | solve | apply _root_.proximal_objective_proper_closed_convex_of_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.proximal_objective_proper_closed_convex_of_proper_closed_convex <;> assumption

#print axioms recovered_16

lemma recovered_17 (x v y : E) :
    f y + (((1 / (2 * μ) : ℝ) * ‖v - y‖ ^ (2 : ℕ) : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) : ℝ) : EReal) =
      outer_moreau_penalty (f := f) (μ := μ) x y +
        (((1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ)))) : ℝ) *
            ‖(x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.two_stage_moreau_integrand_eq_outer_kernel
  | exact _root_.two_stage_moreau_integrand_eq_outer_kernel (x := x) (v := v) (y := y)
  | solve | apply _root_.two_stage_moreau_integrand_eq_outer_kernel <;> assumption
  | solve | symm; apply _root_.two_stage_moreau_integrand_eq_outer_kernel <;> assumption

#print axioms recovered_17

lemma recovered_18
    (x v : E) :
    let ν : PosReal :=
      ⟨(μ : ℝ) * (((μ + 1 : PosReal) : ℝ)),
        by
          have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
          have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
            simpa using add_pos hμ zero_lt_one
          exact mul_pos hμ hmu1⟩
    let T : E → E := fun z ↦ x + (((μ + 1 : PosReal) : ℝ)) • (z - x)
    proximal_objective (M[μ, f]) x v = M[ν, outer_moreau_penalty (f := f) (μ := μ) x] (T v) := by
  first
  | exact _root_.proximal_objective_moreau_envelope_eq_outer_moreau_envelope
  | exact _root_.proximal_objective_moreau_envelope_eq_outer_moreau_envelope (x := x) (v := v)
  | solve | apply _root_.proximal_objective_moreau_envelope_eq_outer_moreau_envelope <;> assumption
  | solve | symm; apply _root_.proximal_objective_moreau_envelope_eq_outer_moreau_envelope <;> assumption

#print axioms recovered_18

lemma recovered_19 (x : E) :
    outer_moreau_penalty (f := f) (μ := μ) x =
      ((((μ + 1 : PosReal)⁻¹ : PosReal) : EReal) •
        (fun z : E ↦ proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z)) := by
  first
  | exact _root_.outer_moreau_penalty_eq_inv_scaled_proximal_objective
  | exact _root_.outer_moreau_penalty_eq_inv_scaled_proximal_objective (x := x)
  | solve | apply _root_.outer_moreau_penalty_eq_inv_scaled_proximal_objective <;> assumption
  | solve | symm; apply _root_.outer_moreau_penalty_eq_inv_scaled_proximal_objective <;> assumption

#print axioms recovered_19

lemma recovered_20 {x : E}
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (outer_moreau_penalty (f := f) (μ := μ) x) ∧
      LowerSemicontinuous (outer_moreau_penalty (f := f) (μ := μ) x) ∧
      is_convex_function (outer_moreau_penalty (f := f) (μ := μ) x) := by
  first
  | exact _root_.outer_moreau_penalty_proper_closed_convex
  | exact _root_.outer_moreau_penalty_proper_closed_convex (x := x) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.outer_moreau_penalty_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.outer_moreau_penalty_proper_closed_convex <;> assumption

#print axioms recovered_20

lemma recovered_21 {G : E → EReal} {ν : PosReal} {u : E}
    (hu : IsMinOn G Set.univ u) :
    IsMinOn (M[ν, G]) Set.univ u := by
  first
  | exact _root_.moreau_envelope_isMinOn_of_isMinOn
  | exact _root_.moreau_envelope_isMinOn_of_isMinOn (G := G) (ν := ν) (u := u) (hu := hu)
  | solve | apply _root_.moreau_envelope_isMinOn_of_isMinOn <;> assumption
  | solve | symm; apply _root_.moreau_envelope_isMinOn_of_isMinOn <;> assumption

#print axioms recovered_21

lemma recovered_22
    {G : E → EReal} (hG_proper : IsProperExtendedRealFunction G)
    (hG_closed : LowerSemicontinuous G) (hG_convex : is_convex_function G)
    {ν : PosReal} {u y : E} (hu : IsMinOn G Set.univ u)
    (huniq : ∀ z, IsMinOn G Set.univ z → z = u)
    (hy : IsMinOn (M[ν, G]) Set.univ y) (hvalue : M[ν, G] y = G u) :
    y = u := by
  first
  | exact _root_.moreau_minimizer_eq_unique_outer_minimizer_of_value_match
  | exact _root_.moreau_minimizer_eq_unique_outer_minimizer_of_value_match (G := G) (hG_proper := hG_proper) (hG_closed := hG_closed) (hG_convex := hG_convex) (ν := ν) (u := u) (y := y) (hu := hu) (huniq := huniq) (hy := hy) (hvalue := hvalue)
  | solve | apply _root_.moreau_minimizer_eq_unique_outer_minimizer_of_value_match <;> assumption
  | solve | symm; apply _root_.moreau_minimizer_eq_unique_outer_minimizer_of_value_match <;> assumption

#print axioms recovered_22

lemma recovered_23
    {x : E} (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {ν : PosReal} {u y : E}
    (hu :
      IsMinOn (outer_moreau_penalty (f := f) (μ := μ) x) Set.univ u)
    (huniq :
      ∀ z,
        IsMinOn (outer_moreau_penalty (f := f) (μ := μ) x) Set.univ z → z = u)
    (hy :
      IsMinOn (M[ν, outer_moreau_penalty (f := f) (μ := μ) x]) Set.univ y) :
    y = u := by
  first
  | exact _root_.eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer
  | exact _root_.eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer (x := x) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (ν := ν) (u := u) (y := y) (hu := hu) (huniq := huniq) (hy := hy)
  | solve | apply _root_.eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer <;> assumption
  | solve | symm; apply _root_.eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer <;> assumption

#print axioms recovered_23

lemma recovered_24 (x v : E) :
    lineMap x (x + (((μ + 1 : PosReal) : ℝ)) • (v - x))
      (1 / (((μ + 1 : PosReal) : ℝ))) = v := by
  first
  | exact _root_.lineMap_transport_self
  | exact _root_.lineMap_transport_self (x := x) (v := v)
  | solve | apply _root_.lineMap_transport_self <;> assumption
  | solve | symm; apply _root_.lineMap_transport_self <;> assumption

#print axioms recovered_24

theorem recovered_25
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {x u : E}
    (hprox : prox[((μ + 1 : ℝ) : EReal) • f] x = {u}) :
    prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  first
  | exact _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong
  | exact _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong <;> assumption
  | solve | symm; apply _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong <;> assumption

#print axioms recovered_25

theorem recovered_26
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x : E) :
    ∃ u : E,
      prox[((μ + 1 : ℝ) : EReal) • f] x = {u} ∧
      prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  first
  | exact _root_.prox_moreau_envelope_eq_singleton_of_proper_closed_convex
  | exact _root_.prox_moreau_envelope_eq_singleton_of_proper_closed_convex (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.prox_moreau_envelope_eq_singleton_of_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.prox_moreau_envelope_eq_singleton_of_proper_closed_convex <;> assumption

#print axioms recovered_26
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → EReal) (μ : PosReal)

                                                                     
                                                                                                
                                                                                            
                                                                                               
                                                                                      
                                                                                              
                                                                          
                                                              
                                                                                         
                                                             
                                           

theorem recovered_27
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {x u : E}
    (hprox : prox[((μ + 1 : ℝ) : EReal) • f] x = {u}) :
    prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  first
  | exact _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton
  | exact _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_27
end


end


end Recovery_F_9a80f2d1c092941d3a821787
