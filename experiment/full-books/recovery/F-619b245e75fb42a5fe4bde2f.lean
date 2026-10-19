import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_619b245e75fb42a5fe4bde2f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name












                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                                 
                            

                                                                               
                                                                                             
                                          

                                                                                         
                                
                                                                              
                                                                                             
                                      
                                                                              
                                                                                     

                                                                                               
                                                                                     
                                                                                            
                                                    

variable
  {f : E → ℝ} {g : E → EReal} {Lf : NNReal}
  (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
  (hf_convex : ConvexOn ℝ Set.univ f)
  {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
  (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
  (hsteps : uses_generalized_conditional_gradient_standard_stepsize_rule f g Lf x p t)
  {Ω : ℝ}
  (hΩ : ∀ u ∈ effective_domain g, ∀ v ∈ effective_domain g, ‖u - v‖ ≤ Ω)

local notation "F" => composite_model_objective f.toEReal g
local notation "F_opt" => generalized_conditional_gradient_optimal_value f.toEReal g

                                                                                            
           

private lemma recovered_0
    {xStar : E} (hxStar : xStar ∈ unconstrained_problem_solutions F) :
    F_opt = F xStar := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_optimal_value_eq_of_mem_optimal_set")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_optimal_value_eq_of_mem_optimal_set") (xStar := xStar) (hxStar := hxStar)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_optimal_value_eq_of_mem_optimal_set") <;> assumption

#print axioms recovered_0

lemma recovered_1
    (k : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize k ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.conditional_gradient_predefined_diminishing_stepsize_mem_Icc
  | exact _root_.conditional_gradient_predefined_diminishing_stepsize_mem_Icc (k := k)
  | solve | apply _root_.conditional_gradient_predefined_diminishing_stepsize_mem_Icc <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    x k ∈ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_trajectory_mem_effective_domain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_trajectory_mem_effective_domain") (hproblem := hproblem) (htraj := htraj) (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_trajectory_mem_effective_domain") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y : E} (hy : y ∈ effective_domain g) :
    F y = (((f y) + (g y).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_real_of_mem_effective_domain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_real_of_mem_effective_domain") (hproblem := hproblem) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_real_of_mem_effective_domain") <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y : E} (hy : y ∈ effective_domain g) :
    (F y).toReal = f y + (g y).toReal := by
  first
  | exact _root_.composite_model_objective_toReal_eq_of_mem_effective_domain
  | exact _root_.composite_model_objective_toReal_eq_of_mem_effective_domain (hproblem := hproblem) (y := y) (hy := hy)
  | solve | apply _root_.composite_model_objective_toReal_eq_of_mem_effective_domain <;> assumption

#print axioms recovered_4

private lemma recovered_5
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g) (hq : q ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y) :
    S[f, g](y) =
      (((inner ℝ (∇ f y) (y - q) + (g y).toReal - (g q).toReal : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hq := hq) (hqmin := hqmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin") <;> assumption

#print axioms recovered_5

private lemma recovered_6
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g) (hq : q ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y) :
    (S[f, g](y)).toReal =
      inner ℝ (∇ f y) (y - q) + (g y).toReal - (g q).toReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hq := hq) (hqmin := hqmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin") <;> assumption

#print axioms recovered_6

lemma recovered_7
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    S[f, g](x k) = (((S[f, g](x k)).toReal : ℝ) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_toReal
  | exact _root_.generalized_conditional_gradient_norm_eq_coe_toReal (hproblem := hproblem) (htraj := htraj) (k := k)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_coe_toReal <;> assumption

#print axioms recovered_7

private lemma recovered_8
    {Sx : ℝ} (hSx : 0 ≤ Sx) (y q : E) :
    conditional_gradient_adaptive_stepsize Sx Lf y q ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_adaptive_stepsize_mem_Icc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_adaptive_stepsize_mem_Icc") (Sx := Sx) (hSx := hSx) (y := y) (q := q)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_adaptive_stepsize_mem_Icc") <;> assumption

#print axioms recovered_8

lemma recovered_9
    {Sx alpha : ℝ} (hSx : 0 ≤ Sx) (halpha : alpha ∈ Set.Icc (0 : ℝ) 1)
    (y q : E) :
    -(conditional_gradient_adaptive_stepsize Sx Lf y q) * Sx +
        ((((conditional_gradient_adaptive_stepsize Sx Lf y q) ^ (2 : ℕ) * (Lf : ℝ)) / 2) *
          ‖q - y‖ ^ (2 : ℕ)) ≤
      -alpha * Sx + (((alpha ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖q - y‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.adaptive_stepsize_upper_model_value_le_of_mem_Icc
  | exact _root_.adaptive_stepsize_upper_model_value_le_of_mem_Icc (Sx := Sx) (alpha := alpha) (hSx := hSx) (halpha := halpha) (y := y) (q := q)
  | solve | apply _root_.adaptive_stepsize_upper_model_value_le_of_mem_Icc <;> assumption

#print axioms recovered_9

lemma recovered_10
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    F (x k) - F_opt =
      ((((F (x k)).toReal - (F_opt).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_objective_gap_eq_coe_sub_optimal_value
  | exact _root_.generalized_conditional_gradient_objective_gap_eq_coe_sub_optimal_value (hproblem := hproblem) (htraj := htraj) (k := k)
  | solve | apply _root_.generalized_conditional_gradient_objective_gap_eq_coe_sub_optimal_value <;> assumption

#print axioms recovered_10

lemma recovered_11
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    (F (x k) - F_opt).toReal = (F (x k)).toReal - (F_opt).toReal := by
  first
  | exact _root_.objective_gap_toReal_eq_sub_optimal_value
  | exact _root_.objective_gap_toReal_eq_sub_optimal_value (hproblem := hproblem) (htraj := htraj) (k := k)
  | solve | apply _root_.objective_gap_toReal_eq_sub_optimal_value <;> assumption

#print axioms recovered_11

lemma recovered_12
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf) :
    is_l_smooth_on f (effective_domain g) Lf := by
  first
  | exact _root_.generalized_conditional_gradient_smooth_on_effective_domain_g
  | exact _root_.generalized_conditional_gradient_smooth_on_effective_domain_g (hproblem := hproblem)
  | solve | apply _root_.generalized_conditional_gradient_smooth_on_effective_domain_g <;> assumption

#print axioms recovered_12

private lemma recovered_13
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g) (hq : q ∈ effective_domain g)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    y + α • (q - y) ∈ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_trial_mem_effective_domain_of_mem_Icc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_trial_mem_effective_domain_of_mem_Icc") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hq := hq) (α := α) (hα := hα)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.conditional_gradient_trial_mem_effective_domain_of_mem_Icc") <;> assumption

#print axioms recovered_13

private lemma recovered_14
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y : E} (hy : y ∈ effective_domain g) :
    F y = (((F y).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_toReal_of_mem_effective_domain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_toReal_of_mem_effective_domain") (hproblem := hproblem) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.composite_model_objective_eq_coe_toReal_of_mem_effective_domain") <;> assumption

#print axioms recovered_14

private lemma recovered_15
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g) (hq : q ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y) :
    S[f, g](y) = (((S[f, g](y)).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hq := hq) (hqmin := hqmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin") <;> assumption

#print axioms recovered_15

private lemma recovered_16
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y) :
    inner ℝ (∇ f y) q + (g q).toReal ≤ inner ℝ (∇ f y) y + (g y).toReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hqmin := hqmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin") <;> assumption

#print axioms recovered_16

private lemma recovered_17
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y) :
    0 ≤ (S[f, g](y)).toReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hqmin := hqmin)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin") <;> assumption

#print axioms recovered_17

private lemma recovered_18
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    {y q : E} (hy : y ∈ effective_domain g)
    (hqmin : q ∈ generalized_conditional_gradient_argmin f g y)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (F (y + α • (q - y))).toReal ≤
      (F y).toReal - α * (S[f, g](y)).toReal +
        (((α ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖q - y‖ ^ (2 : ℕ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_fundamental_inequality_toReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_fundamental_inequality_toReal") (hproblem := hproblem) (y := y) (q := q) (hy := hy) (hqmin := hqmin) (α := α) (hα := hα)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14.0.generalized_conditional_gradient_fundamental_inequality_toReal") <;> assumption

#print axioms recovered_18
include hproblem htraj hsteps hΩ
                                                                                           
                                                                                

lemma recovered_19
    (k : ℕ) :
    (F (x (k + 1))).toReal ≤
      (F (x k)).toReal -
        conditional_gradient_predefined_diminishing_stepsize k * (S[f, g](x k)).toReal +
          (((conditional_gradient_predefined_diminishing_stepsize k) ^ (2 : ℕ) *
              (Lf : ℝ)) / 2) * ‖p k - x k‖ ^ (2 : ℕ) := by
  first
  | exact _root_.generalized_conditional_gradient_standard_stepsize_model_recurrence
  | exact _root_.generalized_conditional_gradient_standard_stepsize_model_recurrence (k := k)
  | solve | apply _root_.generalized_conditional_gradient_standard_stepsize_model_recurrence <;> assumption

#print axioms recovered_19
omit hproblem htraj hsteps hΩ

include hproblem htraj hsteps hΩ
                                                                                           
                                                  

lemma recovered_20
    (k : ℕ) :
    (F (x (k + 1))).toReal ≤
      (F (x k)).toReal -
        conditional_gradient_predefined_diminishing_stepsize k * (S[f, g](x k)).toReal +
          (((Lf : ℝ) * Ω ^ (2 : ℕ)) / 2) *
            (conditional_gradient_predefined_diminishing_stepsize k) ^ (2 : ℕ) := by
  first
  | exact _root_.generalized_conditional_gradient_standard_stepsize_value_recurrence
  | exact _root_.generalized_conditional_gradient_standard_stepsize_value_recurrence (k := k)
  | solve | apply _root_.generalized_conditional_gradient_standard_stepsize_value_recurrence <;> assumption

#print axioms recovered_20
omit hproblem htraj hsteps hΩ

include hproblem htraj hsteps hΩ
                                                                                    
                                                                                               
                                         

lemma recovered_21
    (k : ℕ) :
    (F (x (k + 1)) - F_opt).toReal ≤
      (F (x k) - F_opt).toReal -
        conditional_gradient_predefined_diminishing_stepsize k * (S[f, g](x k)).toReal +
          (((Lf : ℝ) * Ω ^ (2 : ℕ)) / 2) *
            (conditional_gradient_predefined_diminishing_stepsize k) ^ (2 : ℕ) := by
  first
  | exact _root_.generalized_conditional_gradient_standard_stepsize_recurrence
  | exact _root_.generalized_conditional_gradient_standard_stepsize_recurrence (k := k)
  | solve | apply _root_.generalized_conditional_gradient_standard_stepsize_recurrence <;> assumption

#print axioms recovered_21
omit hproblem htraj hsteps hΩ

                                                                                                
                                                                                  

lemma recovered_22
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    (F (x k) - F_opt).toReal ≤ (S[f, g](x k)).toReal := by
  first
  | exact _root_.generalized_conditional_gradient_objective_gap_toReal_le_norm_toReal
  | exact _root_.generalized_conditional_gradient_objective_gap_toReal_le_norm_toReal (hproblem := hproblem) (hf_convex := hf_convex) (htraj := htraj) (k := k)
  | solve | apply _root_.generalized_conditional_gradient_objective_gap_toReal_le_norm_toReal <;> assumption

#print axioms recovered_22

lemma recovered_23
    (hproblem : IsGeneralizedConditionalGradientProblem f.toEReal g Lf)
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t)
    (k : ℕ) :
    0 ≤ (F (x k) - F_opt).toReal := by
  first
  | exact _root_.generalized_conditional_gradient_objective_gap_toReal_nonneg
  | exact _root_.generalized_conditional_gradient_objective_gap_toReal_nonneg (hproblem := hproblem) (htraj := htraj) (k := k)
  | solve | apply _root_.generalized_conditional_gradient_objective_gap_toReal_nonneg <;> assumption

#print axioms recovered_23
include hproblem hf_convex htraj hsteps hΩ
                                                                  
                                                                                           
                                                                                               
                                                      
                                                     

theorem recovered_24
    {k : ℕ} (hk : 1 ≤ k) :
    F (x k) - F_opt ≤
      (((2 : ℝ) * (Lf : ℝ) * Ω ^ (2 : ℕ) / (k : ℝ) : ℝ) : EReal) := by
  first
  | exact _root_.generalized_conditional_gradient_objective_gap_le_sublinear_rate
  | exact _root_.generalized_conditional_gradient_objective_gap_le_sublinear_rate (k := k) (hk := hk)
  | solve | apply _root_.generalized_conditional_gradient_objective_gap_le_sublinear_rate <;> assumption

#print axioms recovered_24
omit hproblem hf_convex htraj hsteps hΩ

                                         
                                                                                               
                                                                    
                                                                                               
                                                 
include hproblem hf_convex htraj hsteps hΩ
                                                                                         
                                   
                                                                                          
                                                                                           
                                 

theorem recovered_25
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ n ∈ Set.Icc (k / 2 + 2) k,
      S[f, g](x n) ≤
        (((8 * (Lf : ℝ) * Ω ^ (2 : ℕ)) / ((k - 2 : ℕ) : ℝ) : ℝ) : EReal) := by
  first
  | exact _root_.exists_half_tail_generalized_conditional_gradient_gap_le_sublinear_rate
  | exact _root_.exists_half_tail_generalized_conditional_gradient_gap_le_sublinear_rate (k := k) (hk := hk)
  | solve | apply _root_.exists_half_tail_generalized_conditional_gradient_gap_le_sublinear_rate <;> assumption

#print axioms recovered_25
omit hproblem hf_convex htraj hsteps hΩ

end


end


end Recovery_F_619b245e75fb42a5fe4bde2f
