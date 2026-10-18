import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aefe353e381d3763d4923256









                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                                  
                                           

                                                                                              
                                                                                                 
                                                                                                

                                                                  
                                                                                   
                                                                                              
                                                                                                 
                                   
                                                                  
                                                                                    

                                                                                                
                                                                                                  
                                  
                                                                                              
                                                                                       
                                                                            

section

variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}

local notation "F" => composite_model_objective f.toEReal g

                                                                                           
                                                                       

lemma recovered_0
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    p ∈ effective_domain g := by
  first
  | exact _root_.generalized_conditional_gradient_argmin_mem_effective_domain
  | exact _root_.generalized_conditional_gradient_argmin_mem_effective_domain (x := x) (p := p) (hx := hx) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_argmin_mem_effective_domain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (x p : E) (t : ℝ) :
    x + t • (p - x) = (1 - t) • x + t • p := by
  first
  | exact _root_.conditional_gradient_segment_eq_convex_combo
  | exact _root_.conditional_gradient_segment_eq_convex_combo (x := x) (p := p) (t := t)
  | solve | apply _root_.conditional_gradient_segment_eq_convex_combo <;> assumption

#print axioms recovered_1

lemma recovered_2
    {x p : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Lf : ℝ) / 2) * ‖x - (x + t • (p - x))‖ ^ (2 : ℕ) =
      (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.conditional_gradient_segment_quadratic_rewrite
  | exact _root_.conditional_gradient_segment_quadratic_rewrite (x := x) (p := p) (t := t) (ht := ht)
  | solve | apply _root_.conditional_gradient_segment_quadratic_rewrite <;> assumption

#print axioms recovered_2

lemma recovered_3
    {x p : E} (hg_ne_bot : ∀ y, g y ≠ ⊥) (hg_convex : is_convex_function g)
    (hx : x ∈ effective_domain g) (hp_dom : p ∈ effective_domain g)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (x + t • (p - x)) ≤ ((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p := by
  first
  | exact _root_.generalized_conditional_gradient_segment_convex_bound
  | exact _root_.generalized_conditional_gradient_segment_convex_bound (x := x) (p := p) (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (hx := hx) (hp_dom := hp_dom) (t := t) (ht := ht)
  | solve | apply _root_.generalized_conditional_gradient_segment_convex_bound <;> assumption

#print axioms recovered_3

theorem recovered_4
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth : is_l_smooth_on f (effective_domain g) Lf)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (x + t • (p - x)) ≤
      F x - (t : EReal) * S[f, g](x) +
        (((t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ 2 : ℝ) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_fundamental_inequality
  | exact _root_.generalized_conditional_gradient_fundamental_inequality (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (hf_smooth := hf_smooth) (x := x) (p := p) (hx := hx) (hp := hp) (t := t) (ht := ht)
  | solve | apply _root_.generalized_conditional_gradient_fundamental_inequality <;> assumption

#print axioms recovered_4
end

end


end


end Recovery_F_aefe353e381d3763d4923256
