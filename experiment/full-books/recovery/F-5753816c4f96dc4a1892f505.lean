import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Algorithm_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_6
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_7
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5753816c4f96dc4a1892f505










set_option relaxedAutoImplicit true

noncomputable section

universe v

open Metric
open scoped Gradient

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, CompleteSpace (Ei i)] [∀ i, ProperSpace (Ei i)]
variable [Nonempty (Fin p)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

                                                                                          
                                   
                                                                                               
                                                                                  
                                                                       
                                        
                                                                                       
                                                                                                 
                  

                                                                                             
                                                                                                
                                                                                                  

section

variable
  (hconvex : CyclicBlockProximalGradientConvexAssumptions
    f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

local notation "hproblem" =>
  hconvex.toBlockProximalGradientAssumptions
local notation "x0I" =>
  hconvex.interior_effective_domain_point x0

set_option quotPrecheck false in
local notation "x[" k "]" =>
  cyclic_block_proximal_gradient_method hproblem x0I k
set_option quotPrecheck false in
local notation "x[" k "," i "]" =>
  cyclic_block_proximal_gradient_inner_iterate hproblem x[k] i
local notation "F" =>
  composite_model_objective f (separableSum g)
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)
set_option quotPrecheck false in
local notation "x₂[" k "]" => toPiLp x[k]
local notation "XStar₂" => toPiLp '' XStar
set_option quotPrecheck false in
local notation "Δ[" k "]" => (F x[k]).toReal - FOpt
set_option quotPrecheck false in
local notation "RadiusBound" =>
  fun Rα : PosReal ↦
    ∀ ⦃x⦄,
      F x ≤ F x[0] →
      infDist (toPiLp x) XStar₂ ≤ Rα
set_option quotPrecheck false in
local notation "GapBound[" Rα "," k "]" =>
  max
    (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * Δ[0])
    (4 / (cbpg_quadratic_gap_constant Lf Li Rα * ((k - 1 : ℕ) : ℝ)))
set_option quotPrecheck false in
local notation "IterationThreshold[" Rα "," ε "]" =>
  max
      ((2 / Real.log 2) *
        (Real.log (Δ[0]) + Real.log (1 / (ε : ℝ))))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * (ε : ℝ))) +
    1

                                                                     

local instance recovered_0 : DecidableEq (Fin p) := Classical.decEq _

                                                                                          
                                                       

example : @recovered_0 = (by first | exact @_root_.theorem11_7_decidableEqFin | (apply _root_.theorem11_7_decidableEqFin <;> assumption) | (intros; apply _root_.theorem11_7_decidableEqFin <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev theorem11_7_decidableEqFin := @recovered_0

lemma recovered_1
    (k : ℕ) (m : ℕ) (hm : m ≤ p) :
    x[k, m] ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_inner_stage_mem_effective_domain
  | exact _root_.cbpg_inner_stage_mem_effective_domain (k := k) (m := m) (hm := hm)
  | solve | apply _root_.cbpg_inner_stage_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.cbpg_inner_stage_mem_effective_domain <;> assumption

#print axioms recovered_1
alias «cbpg_inner_stage_mem_effective_domain» := recovered_1

lemma recovered_2
    (k : ℕ) :
    x[k] ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_outer_iterate_mem_effective_domain
  | exact _root_.cbpg_outer_iterate_mem_effective_domain (k := k)
  | solve | apply _root_.cbpg_outer_iterate_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.cbpg_outer_iterate_mem_effective_domain <;> assumption

#print axioms recovered_2
alias «cbpg_outer_iterate_mem_effective_domain» := recovered_2

lemma recovered_3
    (k : ℕ) :
    F x[k] ≠ ⊤ ∧ F x[k] ≠ ⊥ := by
  first
  | exact _root_.cbpg_outer_objective_value_finite
  | exact _root_.cbpg_outer_objective_value_finite (k := k)
  | solve | apply _root_.cbpg_outer_objective_value_finite <;> assumption
  | solve | symm; apply _root_.cbpg_outer_objective_value_finite <;> assumption

#print axioms recovered_3
alias «cbpg_outer_objective_value_finite» := recovered_3

lemma recovered_4
    (Rα : PosReal) :
    0 < cbpg_quadratic_gap_constant Lf Li Rα := by
  first
  | exact _root_.cbpg_quadratic_gap_constant_pos
  | exact _root_.cbpg_quadratic_gap_constant_pos (Rα := Rα)
  | solve | apply _root_.cbpg_quadratic_gap_constant_pos <;> assumption
  | solve | symm; apply _root_.cbpg_quadratic_gap_constant_pos <;> assumption

#print axioms recovered_4
alias «cbpg_quadratic_gap_constant_pos» := recovered_4
include hconvex x0

                                                                                               
         

lemma recovered_5
    (k : ℕ) :
    F x[k] ≠ ⊤ := by
  first
  | exact _root_.cbpg_objective_value_ne_top
  | exact _root_.cbpg_objective_value_ne_top (k := k)
  | solve | apply _root_.cbpg_objective_value_ne_top <;> assumption
  | solve | symm; apply _root_.cbpg_objective_value_ne_top <;> assumption

#print axioms recovered_5
alias «cbpg_objective_value_ne_top» := recovered_5

lemma recovered_6
    (k : ℕ) :
    F x[k] ≠ ⊥ := by
  first
  | exact _root_.cbpg_objective_value_ne_bot
  | exact _root_.cbpg_objective_value_ne_bot (k := k)
  | solve | apply _root_.cbpg_objective_value_ne_bot <;> assumption
  | solve | symm; apply _root_.cbpg_objective_value_ne_bot <;> assumption

#print axioms recovered_6
alias «cbpg_objective_value_ne_bot» := recovered_6

lemma recovered_7
    (k : ℕ) :
    0 ≤ Δ[k] := by
  first
  | exact _root_.cbpg_objective_gap_nonneg
  | exact _root_.cbpg_objective_gap_nonneg (k := k)
  | solve | apply _root_.cbpg_objective_gap_nonneg <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_nonneg <;> assumption

#print axioms recovered_7
alias «cbpg_objective_gap_nonneg» := recovered_7

lemma recovered_8
    (k : ℕ) :
    F x[k] - F x[k + 1] =
      ((((F x[k]).toReal - (F x[k + 1]).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.cbpg_objective_step_decrease_real_form
  | exact _root_.cbpg_objective_step_decrease_real_form (k := k)
  | solve | apply _root_.cbpg_objective_step_decrease_real_form <;> assumption
  | solve | symm; apply _root_.cbpg_objective_step_decrease_real_form <;> assumption

#print axioms recovered_8
alias «cbpg_objective_step_decrease_real_form» := recovered_8

lemma recovered_9
    (k : ℕ) :
    Δ[k] - Δ[k + 1] =
      (F x[k]).toReal - (F x[k + 1]).toReal := by
  first
  | exact _root_.cbpg_objective_gap_difference_eq_toReal_difference
  | exact _root_.cbpg_objective_gap_difference_eq_toReal_difference (k := k)
  | solve | apply _root_.cbpg_objective_gap_difference_eq_toReal_difference <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_difference_eq_toReal_difference <;> assumption

#print axioms recovered_9
alias «cbpg_objective_gap_difference_eq_toReal_difference» := recovered_9

lemma recovered_10
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar) :
    F xStar = (FOpt : EReal) := by
  first
  | exact _root_.cbpg_objective_eq_optimal_value_of_mem_optimal_set
  | exact _root_.cbpg_objective_eq_optimal_value_of_mem_optimal_set (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.cbpg_objective_eq_optimal_value_of_mem_optimal_set <;> assumption
  | solve | symm; apply _root_.cbpg_objective_eq_optimal_value_of_mem_optimal_set <;> assumption

#print axioms recovered_10
alias «cbpg_objective_eq_optimal_value_of_mem_optimal_set» := recovered_10

lemma recovered_11
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar) :
    xStar ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_mem_effective_domain_of_mem_optimal_set
  | exact _root_.cbpg_mem_effective_domain_of_mem_optimal_set (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.cbpg_mem_effective_domain_of_mem_optimal_set <;> assumption
  | solve | symm; apply _root_.cbpg_mem_effective_domain_of_mem_optimal_set <;> assumption

#print axioms recovered_11
alias «cbpg_mem_effective_domain_of_mem_optimal_set» := recovered_11

lemma recovered_12
    (k : ℕ) :
    cbpgStepDecreaseBound Li
      (fun z : PiLp 2 Ei ↦ F z)
      (fun m ↦ x₂[m]) k := by
  first
  | exact _root_.cbpg_step_decrease_bound
  | exact _root_.cbpg_step_decrease_bound (k := k)
  | solve | apply _root_.cbpg_step_decrease_bound <;> assumption
  | solve | symm; apply _root_.cbpg_step_decrease_bound <;> assumption

#print axioms recovered_12
alias «cbpg_step_decrease_bound» := recovered_12

abbrev recovered_13
    (k : ℕ) : (i : Fin p) → Ei i :=
  fun j ↦
    block_gradient j x[k + 1] - block_gradient j x[k, j.1] +
      G[Li j; (hproblem).toIsBlockProximalGradientProblem] x[k, j.1] j

                                                                                        
                                                                                

example : @recovered_13 = (by first | exact @_root_.cbpg_final_residual | (apply _root_.cbpg_final_residual <;> assumption) | (intros; apply _root_.cbpg_final_residual <;> assumption)) := rfl
#print axioms recovered_13
abbrev cbpg_final_residual
    (k : ℕ) : (i : Fin p) → Ei i :=
  fun j ↦
    block_gradient j x[k + 1] - block_gradient j x[k, j.1] +
      G[Li j; (hproblem).toIsBlockProximalGradientProblem] x[k, j.1] j

                                                                                        
                                                                                

lemma recovered_14
    {xPoint : (i : Fin p) → Ei i}
    (hxPoint : xPoint ∈ effective_domain (separableSum g)) :
    F xPoint =
      ((((f xPoint).toReal + (∑ j, (g j (xPoint j)).toReal) : ℝ)) : EReal) := by
  first
  | exact _root_.cbpg_objective_eq_real_sum_of_mem_effective_domain
  | exact _root_.cbpg_objective_eq_real_sum_of_mem_effective_domain (xPoint := xPoint) (hxPoint := hxPoint)
  | solve | apply _root_.cbpg_objective_eq_real_sum_of_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.cbpg_objective_eq_real_sum_of_mem_effective_domain <;> assumption

#print axioms recovered_14
alias «cbpg_objective_eq_real_sum_of_mem_effective_domain» := recovered_14

lemma recovered_15
    (k : ℕ) (j : Fin p) {m : ℕ}
    (hj : j.1 + 1 ≤ m) (hm : m ≤ p) :
    x[k, m] j = x[k, j.1 + 1] j := by
  first
  | exact _root_.cbpg_stage_updated_coordinate_eq_later_stage
  | exact _root_.cbpg_stage_updated_coordinate_eq_later_stage (k := k) (j := j) (m := m) (hj := hj) (hm := hm)
  | solve | apply _root_.cbpg_stage_updated_coordinate_eq_later_stage <;> assumption
  | solve | symm; apply _root_.cbpg_stage_updated_coordinate_eq_later_stage <;> assumption

#print axioms recovered_15
alias «cbpg_stage_updated_coordinate_eq_later_stage» := recovered_15

lemma recovered_16
    (k : ℕ) (j : Fin p) :
    x[k, j.1 + 1] j = x[k + 1] j := by
  first
  | exact _root_.cbpg_stage_updated_coordinate_eq_outer_successor
  | exact _root_.cbpg_stage_updated_coordinate_eq_outer_successor (k := k) (j := j)
  | solve | apply _root_.cbpg_stage_updated_coordinate_eq_outer_successor <;> assumption
  | solve | symm; apply _root_.cbpg_stage_updated_coordinate_eq_outer_successor <;> assumption

#print axioms recovered_16
alias «cbpg_stage_updated_coordinate_eq_outer_successor» := recovered_16

lemma recovered_17
    (k : ℕ) (j : Fin p) :
    cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j =
      G[Li j; (hproblem).toIsBlockProximalGradientProblem] x[k, j.1] j +
        (block_gradient j x[k + 1] - block_gradient j x[k, j.1]) := by
  first
  | exact _root_.cbpg_final_residual_coordinate_eq_stage_residual_plus_drift
  | exact _root_.cbpg_final_residual_coordinate_eq_stage_residual_plus_drift (k := k) (j := j)
  | solve | apply _root_.cbpg_final_residual_coordinate_eq_stage_residual_plus_drift <;> assumption
  | solve | symm; apply _root_.cbpg_final_residual_coordinate_eq_stage_residual_plus_drift <;> assumption

#print axioms recovered_17
alias «cbpg_final_residual_coordinate_eq_stage_residual_plus_drift» := recovered_17

lemma recovered_18
    (k : ℕ) (j : Fin p) :
    ‖x[k, j.1] - x[k + 1]‖ ≤ ‖x[k] - x[k + 1]‖ := by
  first
  | exact _root_.cbpg_suffix_displacement_norm_le_outer_step_norm
  | exact _root_.cbpg_suffix_displacement_norm_le_outer_step_norm (k := k) (j := j)
  | solve | apply _root_.cbpg_suffix_displacement_norm_le_outer_step_norm <;> assumption
  | solve | symm; apply _root_.cbpg_suffix_displacement_norm_le_outer_step_norm <;> assumption

#print axioms recovered_18
alias «cbpg_suffix_displacement_norm_le_outer_step_norm» := recovered_18

lemma recovered_19
    (v : (i : Fin p) → Ei i) :
    ‖toPiLp v‖ ≤ Real.sqrt p * ‖v‖ := by
  first
  | exact _root_.toPiLp_norm_le_sqrt_card_mul_raw_norm
  | exact _root_.toPiLp_norm_le_sqrt_card_mul_raw_norm (v := v)
  | solve | apply _root_.toPiLp_norm_le_sqrt_card_mul_raw_norm <;> assumption
  | solve | symm; apply _root_.toPiLp_norm_le_sqrt_card_mul_raw_norm <;> assumption

#print axioms recovered_19
alias «toPiLp_norm_le_sqrt_card_mul_raw_norm» := recovered_19

lemma recovered_20
    (k : ℕ) (j : Fin p) :
    ‖toPiLp x[k, j.1] - toPiLp x[k + 1]‖ ≤
      ‖toPiLp x[k] - toPiLp x[k + 1]‖ := by
  first
  | exact _root_.cbpg_suffix_displacement_toPiLp_norm_le_outer_step
  | exact _root_.cbpg_suffix_displacement_toPiLp_norm_le_outer_step (k := k) (j := j)
  | solve | apply _root_.cbpg_suffix_displacement_toPiLp_norm_le_outer_step <;> assumption
  | solve | symm; apply _root_.cbpg_suffix_displacement_toPiLp_norm_le_outer_step <;> assumption

#print axioms recovered_20
alias «cbpg_suffix_displacement_toPiLp_norm_le_outer_step» := recovered_20

lemma recovered_21
    (k : ℕ) (j : Fin p) :
    ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ≤
      ((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) * ‖x₂[k] - x₂[k + 1]‖ := by
  first
  | exact _root_.cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step
  | exact _root_.cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step (k := k) (j := j)
  | solve | apply _root_.cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step <;> assumption
  | solve | symm; apply _root_.cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step <;> assumption

#print axioms recovered_21
alias «cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step» := recovered_21

lemma recovered_22
    (k : ℕ) (j : Fin p) :
    cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
        block_gradient j x[k + 1] ∈
      euclideanSubdifferential (g j) (x[k + 1] j) := by
  first
  | exact _root_.cbpg_final_residual_coordinate_mem_euclideanSubdifferential
  | exact _root_.cbpg_final_residual_coordinate_mem_euclideanSubdifferential (k := k) (j := j)
  | solve | apply _root_.cbpg_final_residual_coordinate_mem_euclideanSubdifferential <;> assumption
  | solve | symm; apply _root_.cbpg_final_residual_coordinate_mem_euclideanSubdifferential <;> assumption

#print axioms recovered_22
alias «cbpg_final_residual_coordinate_mem_euclideanSubdifferential» := recovered_22

lemma recovered_23 :
    Antitone (fun k ↦ F x[k]) := by
  first
  | exact _root_.cbpg_objective_values_antitone
  | solve | apply _root_.cbpg_objective_values_antitone <;> assumption
  | solve | symm; apply _root_.cbpg_objective_values_antitone <;> assumption

#print axioms recovered_23
alias «cbpg_objective_values_antitone» := recovered_23

lemma recovered_24
    {xPoint d : (i : Fin p) → Ei i}
    (hxPoint : xPoint ∈ interior (effective_domain f)) :
    (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xPoint) d =
      ∑ i, inner ℝ (block_gradient i xPoint) (d i) := by
  first
  | exact _root_.cbpg_fderiv_apply_eq_sum_block_pairings
  | exact _root_.cbpg_fderiv_apply_eq_sum_block_pairings (xPoint := xPoint) (d := d) (hxPoint := hxPoint)
  | solve | apply _root_.cbpg_fderiv_apply_eq_sum_block_pairings <;> assumption
  | solve | symm; apply _root_.cbpg_fderiv_apply_eq_sum_block_pairings <;> assumption

#print axioms recovered_24
alias «cbpg_fderiv_apply_eq_sum_block_pairings» := recovered_24

lemma recovered_25
    {xPoint xStar : (i : Fin p) → Ei i}
    (hxPoint : xPoint ∈ interior (effective_domain f))
    (hxStar : xStar ∈ effective_domain f) :
    ∑ i, inner ℝ (block_gradient i xPoint) (xStar i - xPoint i) ≤
      (f xStar).toReal - (f xPoint).toReal := by
  first
  | exact _root_.cbpg_convex_support_sum_at_point
  | exact _root_.cbpg_convex_support_sum_at_point (xPoint := xPoint) (xStar := xStar) (hxPoint := hxPoint) (hxStar := hxStar)
  | solve | apply _root_.cbpg_convex_support_sum_at_point <;> assumption
  | solve | symm; apply _root_.cbpg_convex_support_sum_at_point <;> assumption

#print axioms recovered_25
alias «cbpg_convex_support_sum_at_point» := recovered_25

lemma recovered_26
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    Δ[k + 1] ≤
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
        dist x₂[k + 1] (toPiLp xStar) := by
  first
  | exact _root_.cbpg_objective_gap_le_final_residual_mul_dist
  | exact _root_.cbpg_objective_gap_le_final_residual_mul_dist (xStar := xStar) (hxStar := hxStar) (k := k)
  | solve | apply _root_.cbpg_objective_gap_le_final_residual_mul_dist <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_le_final_residual_mul_dist <;> assumption

#print axioms recovered_26
alias «cbpg_objective_gap_le_final_residual_mul_dist» := recovered_26

lemma recovered_27
    (k : ℕ) :
    Δ[k + 1] ≤
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
        infDist x₂[k + 1] XStar₂ := by
  first
  | exact _root_.cbpg_objective_gap_le_final_residual_mul_infDist
  | exact _root_.cbpg_objective_gap_le_final_residual_mul_infDist (k := k)
  | solve | apply _root_.cbpg_objective_gap_le_final_residual_mul_infDist <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_le_final_residual_mul_infDist <;> assumption

#print axioms recovered_27
alias «cbpg_objective_gap_le_final_residual_mul_infDist» := recovered_27

lemma recovered_28
    (k : ℕ) :
    ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) ≤
      (p : ℝ) *
        (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
        ‖x₂[k] - x₂[k + 1]‖ ^ (2 : ℕ) := by
  first
  | exact _root_.cbpg_final_residual_norm_sq_le_outer_step
  | exact _root_.cbpg_final_residual_norm_sq_le_outer_step (k := k)
  | solve | apply _root_.cbpg_final_residual_norm_sq_le_outer_step <;> assumption
  | solve | symm; apply _root_.cbpg_final_residual_norm_sq_le_outer_step <;> assumption

#print axioms recovered_28
alias «cbpg_final_residual_norm_sq_le_outer_step» := recovered_28

lemma recovered_29
    (Rα : PosReal)
    (hRα : RadiusBound Rα)
    (k : ℕ) :
    cbpgObjectiveGapSqBound Lf Li Rα
      (fun z : PiLp 2 Ei ↦ F z) (fun m ↦ x₂[m]) FOpt k := by
  first
  | exact _root_.cbpg_objective_gap_sq_bound_of_radius_bound
  | exact _root_.cbpg_objective_gap_sq_bound_of_radius_bound (Rα := Rα) (hRα := hRα) (k := k)
  | solve | apply _root_.cbpg_objective_gap_sq_bound_of_radius_bound <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_sq_bound_of_radius_bound <;> assumption

#print axioms recovered_29
alias «cbpg_objective_gap_sq_bound_of_radius_bound» := recovered_29

lemma recovered_30
    (Rα : PosReal)
    (hRα : RadiusBound Rα)
    (k : ℕ) :
    Δ[k] - Δ[k + 1] ≥
      cbpg_quadratic_gap_constant Lf Li Rα * (Δ[k + 1] ^ (2 : ℕ)) := by
  first
  | exact _root_.cbpg_objective_gap_step_recurrence
  | exact _root_.cbpg_objective_gap_step_recurrence (Rα := Rα) (hRα := hRα) (k := k)
  | solve | apply _root_.cbpg_objective_gap_step_recurrence <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_step_recurrence <;> assumption

#print axioms recovered_30
alias «cbpg_objective_gap_step_recurrence» := recovered_30

lemma recovered_31 :
    ∃ Rα : PosReal, RadiusBound Rα := by
  first
  | exact _root_.cbpg_exists_initial_sublevel_radius
  | solve | apply _root_.cbpg_exists_initial_sublevel_radius <;> assumption
  | solve | symm; apply _root_.cbpg_exists_initial_sublevel_radius <;> assumption

#print axioms recovered_31
alias «cbpg_exists_initial_sublevel_radius» := recovered_31

lemma recovered_32
    (Rα : PosReal) (t : ℝ) :
    let γ : PosReal :=
      ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
        inv_pos.mpr
          (cbpg_quadratic_gap_constant_pos
            Rα)⟩
    4 * (γ : ℝ) / t =
      4 / (cbpg_quadratic_gap_constant Lf Li Rα * t) := by
  dsimp
  by_cases ht : t = 0
  ·                                                                    
    simp [ht]
  · have hc_ne : cbpg_quadratic_gap_constant Lf Li Rα ≠ 0 :=
      (cbpg_quadratic_gap_constant_pos
        Rα).ne'
                                                                          
    field_simp [hc_ne, ht]
#print axioms recovered_32
alias «cbpg_sublinear_term_eq» := recovered_32

lemma recovered_33
    (Rα : PosReal)
    (hRα : RadiusBound Rα) :
    let γ : PosReal :=
      ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
        inv_pos.mpr
          (cbpg_quadratic_gap_constant_pos
            Rα)⟩
    ∀ n : ℕ,
      Δ[n] - Δ[n + 1] ≥
        (1 / (γ : ℝ)) * (Δ[n + 1] ^ (2 : ℕ)) := by
  first
  | exact _root_.cbpg_objective_gap_step_recurrence_with_gamma
  | exact _root_.cbpg_objective_gap_step_recurrence_with_gamma (Rα := Rα) (hRα := hRα)
  | solve | apply _root_.cbpg_objective_gap_step_recurrence_with_gamma <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_step_recurrence_with_gamma <;> assumption

#print axioms recovered_33
alias «cbpg_objective_gap_step_recurrence_with_gamma» := recovered_33

theorem recovered_34
    (Rα : PosReal)
    (hRα : RadiusBound Rα)
    (k : ℕ) (hk : 2 ≤ k) :
    Δ[k] ≤ GapBound[Rα,k] := by
  first
  | exact _root_.CBPG.gap_le_max_of_radius
  | exact _root_.CBPG.gap_le_max_of_radius (Rα := Rα) (hRα := hRα) (k := k) (hk := hk)
  | solve | apply _root_.CBPG.gap_le_max_of_radius <;> assumption
  | solve | symm; apply _root_.CBPG.gap_le_max_of_radius <;> assumption

#print axioms recovered_34
alias «cbpg_objective_gap_le_max_geometric_or_sublinear_of_initial_sublevel_radius» := recovered_34

theorem recovered_35
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ Rα : PosReal,
      RadiusBound Rα ∧
      Δ[k] ≤ GapBound[Rα,k] := by
  first
  | exact _root_.cbpg_objective_gap_le_max_geometric_or_sublinear
  | exact _root_.cbpg_objective_gap_le_max_geometric_or_sublinear (k := k) (hk := hk)
  | solve | apply _root_.cbpg_objective_gap_le_max_geometric_or_sublinear <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_le_max_geometric_or_sublinear <;> assumption

#print axioms recovered_35
alias «cbpg_objective_gap_le_max_geometric_or_sublinear» := recovered_35

theorem recovered_36
    (Rα : PosReal)
    (hRα : RadiusBound Rα)
    (ε : PosReal) (n : ℕ)
    (hn : IterationThreshold[Rα,ε] ≤ (n : ℝ)) :
    Δ[n] ≤ ε := by
  first
  | exact _root_.CBPG.gap_le_of_iteration_bound
  | exact _root_.CBPG.gap_le_of_iteration_bound (Rα := Rα) (hRα := hRα) (ε := ε) (n := n) (hn := hn)
  | solve | apply _root_.CBPG.gap_le_of_iteration_bound <;> assumption
  | solve | symm; apply _root_.CBPG.gap_le_of_iteration_bound <;> assumption

#print axioms recovered_36
alias «cbpg_objective_gap_le_of_iteration_count_bound_of_initial_sublevel_radius» := recovered_36

theorem recovered_37
    (ε : PosReal) (n : ℕ) :
    ∃ Rα : PosReal,
      RadiusBound Rα ∧
      (IterationThreshold[Rα,ε] ≤ (n : ℝ) →
        Δ[n] ≤ ε) := by
  first
  | exact _root_.cbpg_objective_gap_le_of_iteration_count_bound
  | exact _root_.cbpg_objective_gap_le_of_iteration_count_bound (ε := ε) (n := n)
  | solve | apply _root_.cbpg_objective_gap_le_of_iteration_count_bound <;> assumption
  | solve | symm; apply _root_.cbpg_objective_gap_le_of_iteration_count_bound <;> assumption

#print axioms recovered_37
alias «cbpg_objective_gap_le_of_iteration_count_bound» := recovered_37
end

end


end


end Recovery_F_5753816c4f96dc4a1892f505
