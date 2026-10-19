import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e87ffd1ce393302b9894c9a2







                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal}

local notation "F" => composite_model_objective f.toEReal g

                                                                                                   
                                                                              

lemma recovered_0
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain g) :
    F x = (((f x) + (g x).toReal : ℝ) : EReal) := by
  first
  | exact _root_.composite_model_objective_eq_coe_real_of_mem_effective_domain
  | exact _root_.composite_model_objective_eq_coe_real_of_mem_effective_domain (hg_ne_bot := hg_ne_bot) (x := x) (hx := hx)
  | solve | apply _root_.composite_model_objective_eq_coe_real_of_mem_effective_domain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain g) :
    F x = (((F x).toReal : ℝ) : EReal) := by
  first
  | exact _root_.composite_model_objective_eq_coe_toReal_of_mem_effective_domain
  | exact _root_.composite_model_objective_eq_coe_toReal_of_mem_effective_domain (hg_ne_bot := hg_ne_bot) (x := x) (hx := hx)
  | solve | apply _root_.composite_model_objective_eq_coe_toReal_of_mem_effective_domain <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t) :
    ∀ k : ℕ, x k ∈ effective_domain g := by
  first
  | exact _root_.generalized_conditional_gradient_trajectory_mem_effective_domain
  | exact _root_.generalized_conditional_gradient_trajectory_mem_effective_domain (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (x := x) (p := p) (t := t) (htraj := htraj)
  | solve | apply _root_.generalized_conditional_gradient_trajectory_mem_effective_domain <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hg_convex : is_convex_function g)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    x + α • (p - x) ∈ effective_domain g := by
  first
  | exact _root_.conditional_gradient_trial_mem_effective_domain_of_mem_Icc
  | exact _root_.conditional_gradient_trial_mem_effective_domain_of_mem_Icc (hg_convex := hg_convex) (x := x) (p := p) (hx := hx) (hpdom := hpdom) (α := α) (hα := hα)
  | solve | apply _root_.conditional_gradient_trial_mem_effective_domain_of_mem_Icc <;> assumption

#print axioms recovered_3

lemma recovered_4
    {Sx : ℝ} (hSx : 0 ≤ Sx) (Lf : NNReal) (x p : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x p ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.conditional_gradient_adaptive_stepsize_mem_Icc
  | exact _root_.conditional_gradient_adaptive_stepsize_mem_Icc (Sx := Sx) (hSx := hSx) (Lf := Lf) (x := x) (p := p)
  | solve | apply _root_.conditional_gradient_adaptive_stepsize_mem_Icc <;> assumption

#print axioms recovered_4

lemma recovered_5
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    S[f, g](x) =
      (((inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin (hg_ne_bot := hg_ne_bot) (x := x) (p := p) (hx := hx) (hpdom := hpdom) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    (S[f, g](x)).toReal =
      inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal := by
  first
  | exact _root_.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin (hg_ne_bot := hg_ne_bot) (x := x) (p := p) (hx := hx) (hpdom := hpdom) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin <;> assumption

#print axioms recovered_6

lemma recovered_7
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    S[f, g](x) = (((S[f, g](x)).toReal : ℝ) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin (hg_ne_bot := hg_ne_bot) (x := x) (p := p) (hx := hx) (hpdom := hpdom) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin <;> assumption

#print axioms recovered_7

lemma recovered_8
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    inner ℝ (∇ f x) p + (g p).toReal ≤ inner ℝ (∇ f x) x + (g x).toReal := by
  first
  | exact _root_.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin (hg_ne_bot := hg_ne_bot) (x := x) (p := p) (hx := hx) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin <;> assumption

#print axioms recovered_8

lemma recovered_9
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    0 ≤ (S[f, g](x)).toReal := by
  first
  | exact _root_.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin (hg_ne_bot := hg_ne_bot) (x := x) (p := p) (hx := hx) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin <;> assumption

#print axioms recovered_9

lemma recovered_10
    {Lf : NNReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth_on_effective_domain_g : is_l_smooth_on f (effective_domain g) Lf)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (F (x + α • (p - x))).toReal ≤
      (F x).toReal - α * (S[f, g](x)).toReal +
        (((α ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.generalized_conditional_gradient_fundamental_inequality_toReal
  | exact _root_.generalized_conditional_gradient_fundamental_inequality_toReal (Lf := Lf) (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (hf_smooth_on_effective_domain_g := hf_smooth_on_effective_domain_g) (x := x) (p := p) (hx := hx) (hp := hp) (α := α) (hα := hα)
  | solve | apply _root_.generalized_conditional_gradient_fundamental_inequality_toReal <;> assumption

#print axioms recovered_10

theorem recovered_11
    {Lf : NNReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth_on_effective_domain_g : is_l_smooth_on f (effective_domain g) Lf)
    {Ω : ℝ}
    (hΩ : ∀ u ∈ effective_domain g, ∀ v ∈ effective_domain g, ‖u - v‖ ≤ Ω)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    let s := conditional_gradient_adaptive_stepsize (S[f, g](x)).toReal Lf x p
    F x - F (x + s • (p - x)) ≥
      ((1 / 2 : ℝ) *
          min ((S[f, g](x)).toReal)
            ((S[f, g](x)).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_adaptive_trial_sufficient_decrease
  | exact _root_.generalized_conditional_gradient_adaptive_trial_sufficient_decrease (Lf := Lf) (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (hf_smooth_on_effective_domain_g := hf_smooth_on_effective_domain_g) (Ω := Ω) (hΩ := hΩ) (x := x) (p := p) (hx := hx) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_adaptive_trial_sufficient_decrease <;> assumption

#print axioms recovered_11

theorem recovered_12
    {Lf : NNReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth_on_effective_domain_g : is_l_smooth_on f (effective_domain g) Lf)
    {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (hrule : uses_generalized_conditional_gradient_adaptive_or_exact_stepsize_rule f g Lf x p t)
    {Ω : ℝ}
    (hΩ : ∀ u ∈ effective_domain g, ∀ v ∈ effective_domain g, ‖u - v‖ ≤ Ω)
    (k : ℕ) :
    F (x k) - F (x (k + 1)) ≥
      ((1 / 2 : ℝ) *
          min ((S[f, g](x k)).toReal)
            ((S[f, g](x k)).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) : EReal) := by
  first
  | exact _root_.conditional_gradient_sufficient_decrease
  | exact _root_.conditional_gradient_sufficient_decrease (Lf := Lf) (hg_ne_bot := hg_ne_bot) (hg_convex := hg_convex) (hf_smooth_on_effective_domain_g := hf_smooth_on_effective_domain_g) (x := x) (p := p) (t := t) (htraj := htraj) (hrule := hrule) (Ω := Ω) (hΩ := hΩ) (k := k)
  | solve | apply _root_.conditional_gradient_sufficient_decrease <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_e87ffd1ce393302b9894c9a2
