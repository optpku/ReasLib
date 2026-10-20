import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_27
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_1
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_25
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_6
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_12
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_26
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_7
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_8
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e82b6ccef446516dc039057c











noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                                  
                            

                                                                                    
                                                                                                
                           

                                                                                        
                                                                     
                                                                                                
                                                                         
                                                                                                 
                                                 
                                                                                         
                                                                
                                                                                                

                                                                                               
                                                                                          
                                                                                                
                                                                                               
                                                             

variable {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
local notation "f₀" => fun y ↦ EReal.toReal (f y)
local notation "f_opt" => generalized_conditional_gradient_optimal_value f (extendedIndicator C)
local notation "F" => composite_model_objective f (extendedIndicator C)
variable
  [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
  {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
  (htraj :
    is_generalized_conditional_gradient_trajectory
      (fun y : E ↦ EReal.toReal (f y)) (extendedIndicator C) x p t)
  (hsteps :
    uses_generalized_conditional_gradient_adaptive_or_exact_stepsize_rule
      (fun y : E ↦ EReal.toReal (f y)) (extendedIndicator C) Lf x p t)

local notation "λ" => min (σ * δ / (8 * (Lf : ℝ))) (1 / 2 : ℝ)

                                                                                         
                      

lemma recovered_0
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    x k ∈ C := by
  first
  | exact _root_.conditional_gradient_iterate_mem_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_iterate_mem_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_iterate_mem_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_iterate_mem_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_iterate_mem_constraint
  | exact _root_.conditional_gradient_iterate_mem_constraint (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_iterate_mem_constraint <;> assumption
  | solve | symm; apply _root_.conditional_gradient_iterate_mem_constraint <;> assumption

#print axioms recovered_0
alias «conditional_gradient_iterate_mem_constraint» := recovered_0

lemma recovered_1
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    S[f₀, extendedIndicator C](x k) =
      ((inner ℝ (∇ f₀ (x k)) (x k - p k) : ℝ) : EReal) := by
  first
  | exact _root_.conditional_gradient_norm_eq_coe_inner_sub (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_norm_eq_coe_inner_sub (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_norm_eq_coe_inner_sub (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_norm_eq_coe_inner_sub (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_norm_eq_coe_inner_sub
  | exact _root_.conditional_gradient_norm_eq_coe_inner_sub (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_norm_eq_coe_inner_sub <;> assumption
  | solve | symm; apply _root_.conditional_gradient_norm_eq_coe_inner_sub <;> assumption

#print axioms recovered_1
alias «conditional_gradient_norm_eq_coe_inner_sub» := recovered_1

lemma recovered_2
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    0 ≤ (S[f₀, extendedIndicator C](x k)).toReal := by
  first
  | exact _root_.conditional_gradient_gap_toReal_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_gap_toReal_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_toReal_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_toReal_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_gap_toReal_nonneg
  | exact _root_.conditional_gradient_gap_toReal_nonneg (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_toReal_nonneg <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_toReal_nonneg <;> assumption

#print axioms recovered_2
alias «conditional_gradient_gap_toReal_nonneg» := recovered_2

lemma recovered_3
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    f (x k) - f_opt =
      ((((f (x k)).toReal - (f_opt).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value
  | exact _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_eq_coe_sub_optimal_value <;> assumption

#print axioms recovered_3
alias «conditional_gradient_objective_gap_eq_coe_sub_optimal_value» := recovered_3

lemma recovered_4
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    (f (x k) - f_opt).toReal ≤
      (S[f₀, extendedIndicator C](x k)).toReal := by
  first
  | exact _root_.conditional_gradient_objective_gap_toReal_le_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_objective_gap_toReal_le_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_toReal_le_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_toReal_le_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_objective_gap_toReal_le_gap
  | exact _root_.conditional_gradient_objective_gap_toReal_le_gap (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_toReal_le_gap <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_toReal_le_gap <;> assumption

#print axioms recovered_4
alias «conditional_gradient_objective_gap_toReal_le_gap» := recovered_4

lemma recovered_5
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf] :
    0 ≤ λ := by
  first
  | exact _root_.conditional_gradient_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | solve | apply _root_.conditional_gradient_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_lambda_nonneg
  | solve | apply _root_.conditional_gradient_lambda_nonneg <;> assumption
  | solve | symm; apply _root_.conditional_gradient_lambda_nonneg <;> assumption

#print axioms recovered_5
alias «conditional_gradient_lambda_nonneg» := recovered_5

lemma recovered_6
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf] :
    0 ≤ 1 - λ := by
  first
  | exact _root_.conditional_gradient_one_sub_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | solve | apply _root_.conditional_gradient_one_sub_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_one_sub_lambda_nonneg (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_one_sub_lambda_nonneg
  | solve | apply _root_.conditional_gradient_one_sub_lambda_nonneg <;> assumption
  | solve | symm; apply _root_.conditional_gradient_one_sub_lambda_nonneg <;> assumption

#print axioms recovered_6
alias «conditional_gradient_one_sub_lambda_nonneg» := recovered_6

lemma recovered_7
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf] :
    is_l_smooth_on f₀ (effective_domain (extendedIndicator C)) Lf := by
  first
  | exact _root_.conditional_gradient_f_toReal_smooth_on_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | solve | apply _root_.conditional_gradient_f_toReal_smooth_on_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_f_toReal_smooth_on_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_f_toReal_smooth_on_constraint
  | solve | apply _root_.conditional_gradient_f_toReal_smooth_on_constraint <;> assumption
  | solve | symm; apply _root_.conditional_gradient_f_toReal_smooth_on_constraint <;> assumption

#print axioms recovered_7
alias «conditional_gradient_f_toReal_smooth_on_constraint» := recovered_7

lemma recovered_8
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    {y : E} (hy : y ∈ C) :
    composite_model_objective
        (fun z ↦ (((f z).toReal : ℝ) : EReal))
        (extendedIndicator C) y =
      (((f y).toReal : ℝ) : EReal) := by
  first
  | exact _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (y := y) (hy := hy)
  | solve | apply _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal
  | exact _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal (y := y) (hy := hy)
  | solve | apply _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal <;> assumption
  | solve | symm; apply _root_.conditional_gradient_auxiliary_objective_eq_coe_toReal <;> assumption

#print axioms recovered_8
alias «conditional_gradient_auxiliary_objective_eq_coe_toReal» := recovered_8

lemma recovered_9
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    S[f₀, extendedIndicator C](x k) =
      (((S[f₀, extendedIndicator C](x k)).toReal : ℝ) : EReal) := by
  first
  | exact _root_.conditional_gradient_gap_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_gap_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_eq_coe_toReal (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_gap_eq_coe_toReal
  | exact _root_.conditional_gradient_gap_eq_coe_toReal (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_eq_coe_toReal <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_eq_coe_toReal <;> assumption

#print axioms recovered_9
alias «conditional_gradient_gap_eq_coe_toReal» := recovered_9

lemma recovered_10
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (hexact :
      uses_generalized_conditional_gradient_exact_line_search_rule
        f₀ (extendedIndicator C) x p t)
    (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (f (x (k + 1))).toReal ≤
      (f (x k + s • (p k - x k))).toReal := by
  first
  | exact _root_.conditional_gradient_exact_step_vs_trial_point (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_exact_step_vs_trial_point (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (hexact := hexact) (k := k) (s := s) (hs := hs)
  | solve | apply _root_.conditional_gradient_exact_step_vs_trial_point (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_exact_step_vs_trial_point (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_exact_step_vs_trial_point
  | exact _root_.conditional_gradient_exact_step_vs_trial_point (htraj := htraj) (hexact := hexact) (k := k) (s := s) (hs := hs)
  | solve | apply _root_.conditional_gradient_exact_step_vs_trial_point <;> assumption
  | solve | symm; apply _root_.conditional_gradient_exact_step_vs_trial_point <;> assumption

#print axioms recovered_10
alias «conditional_gradient_exact_step_vs_trial_point» := recovered_10

lemma recovered_11
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    (f (x k) - f_opt).toReal =
      (f (x k)).toReal - (f_opt).toReal := by
  first
  | exact _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value
  | exact _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value <;> assumption
  | solve | symm; apply _root_.conditional_gradient_gap_toReal_eq_objective_minus_optimal_value <;> assumption

#print axioms recovered_11
alias «conditional_gradient_gap_toReal_eq_objective_minus_optimal_value» := recovered_11

lemma recovered_12
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ)
    (hpx : p k ≠ x k) :
    (σ * δ / (8 * (Lf : ℝ))) *
        (S[f₀, extendedIndicator C](x k)).toReal ≤
      (S[f₀, extendedIndicator C](x k)).toReal ^ (2 : ℕ) /
        (2 * (Lf : ℝ) * ‖x k - p k‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k) (hpx := hpx)
  | solve | apply _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor
  | exact _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor (htraj := htraj) (k := k) (hpx := hpx)
  | solve | apply _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor <;> assumption
  | solve | symm; apply _root_.conditional_gradient_ratio_branch_ge_strong_convex_factor <;> assumption

#print axioms recovered_12
alias «conditional_gradient_ratio_branch_ge_strong_convex_factor» := recovered_12

lemma recovered_13
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (k : ℕ) :
    let s := conditional_gradient_adaptive_stepsize
      (S[f₀, extendedIndicator C](x k)).toReal Lf (x k) (p k)
    let xTilde := x k + s • (p k - x k)
    λ * (S[f₀, extendedIndicator C](x k)).toReal ≤
      (f (x k)).toReal - (f xTilde).toReal := by
  first
  | exact _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap
  | exact _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap (htraj := htraj) (k := k)
  | solve | apply _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap <;> assumption
  | solve | symm; apply _root_.conditional_gradient_adaptive_trial_drop_ge_lambda_gap <;> assumption

#print axioms recovered_13
alias «conditional_gradient_adaptive_trial_drop_ge_lambda_gap» := recovered_13

lemma recovered_14
    [hproblem : IsStronglyConvexConditionalGradientProblem f C σ δ Lf]
    (htraj :
      is_generalized_conditional_gradient_trajectory
        f₀ (extendedIndicator C) x p t)
    (hsteps :
      uses_generalized_conditional_gradient_adaptive_or_exact_stepsize_rule
        f₀ (extendedIndicator C) Lf x p t)
    (k : ℕ) :
    λ * (S[f₀, extendedIndicator C](x k)).toReal ≤
      (f (x k)).toReal - (f (x (k + 1))).toReal := by
  first
  | exact _root_.conditional_gradient_step_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_step_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (htraj := htraj) (hsteps := hsteps) (k := k)
  | solve | apply _root_.conditional_gradient_step_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_step_drop_ge_lambda_gap (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_step_drop_ge_lambda_gap
  | exact _root_.conditional_gradient_step_drop_ge_lambda_gap (htraj := htraj) (hsteps := hsteps) (k := k)
  | solve | apply _root_.conditional_gradient_step_drop_ge_lambda_gap <;> assumption
  | solve | symm; apply _root_.conditional_gradient_step_drop_ge_lambda_gap <;> assumption

#print axioms recovered_14
alias «conditional_gradient_step_drop_ge_lambda_gap» := recovered_14
include hproblem htraj hsteps

                                                                                            
                                                                                         
                                                        
                                    
                                                                                       
                                                                                    
                                                   

theorem recovered_15
    (k : ℕ) :
    (f (x (k + 1)) - f_opt).toReal ≤
      (1 - λ) *
        (f (x k) - f_opt).toReal := by
  first
  | exact _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor
  | exact _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_step_le_linear_rate_factor <;> assumption

#print axioms recovered_15
alias «conditional_gradient_objective_gap_step_le_linear_rate_factor» := recovered_15

theorem recovered_16
    (k : ℕ) :
    (f (x k) - f_opt).toReal ≤
      (1 - λ) ^ k *
        (f (x 0) - f_opt).toReal := by
  first
  | exact _root_.conditional_gradient_objective_gap_le_geometric_rate (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf)
  | exact _root_.conditional_gradient_objective_gap_le_geometric_rate (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_le_geometric_rate (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_le_geometric_rate (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) <;> assumption
  | exact _root_.conditional_gradient_objective_gap_le_geometric_rate
  | exact _root_.conditional_gradient_objective_gap_le_geometric_rate (k := k)
  | solve | apply _root_.conditional_gradient_objective_gap_le_geometric_rate <;> assumption
  | solve | symm; apply _root_.conditional_gradient_objective_gap_le_geometric_rate <;> assumption

#print axioms recovered_16
alias «conditional_gradient_objective_gap_le_geometric_rate» := recovered_16
end


end


end Recovery_F_e82b6ccef446516dc039057c
