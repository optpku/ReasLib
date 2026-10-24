import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Algorithm_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Proposition_11_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ebd4d572512b0b9abb254dbc





                                                                               

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

                                                                    

                                                                      
                                             
                                                                                           
                                                                                          
                                                                                
                                                                                              
                                                                              

                                                                                                 
                                                                                                  
                                                                                             
                                                                                                 
                                                                                               
                                       
  

section

variable {ι : Type u} [Fintype ι] [Nonempty ι]

                                                                                              
             

def recovered_0 (Li : ι → PosReal) : PosReal :=
  Finset.univ.inf' Finset.univ_nonempty Li

                                                                                              
             

example : @recovered_0 = (by first | exact @_root_.cbpg_min_block_stepsize | (apply _root_.cbpg_min_block_stepsize <;> assumption) | (intros; apply _root_.cbpg_min_block_stepsize <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (Li : ι → PosReal) : PosReal :=
  Finset.univ.sup' Finset.univ_nonempty Li

                                                                                        
             

example : @recovered_1 = (by first | exact @_root_.cbpg_max_block_stepsize | (apply _root_.cbpg_max_block_stepsize <;> assumption) | (intros; apply _root_.cbpg_max_block_stepsize <;> assumption)) := rfl
#print axioms recovered_1

theorem recovered_2 (Li : ι → PosReal) :
    cbpg_max_block_stepsize Li =
      Finset.univ.sup' Finset.univ_nonempty Li := by
  first
  | exact _root_.cbpg_max_block_stepsize_def
  | exact _root_.cbpg_max_block_stepsize_def (Li := Li)
  | solve | apply _root_.cbpg_max_block_stepsize_def <;> assumption
  | solve | symm; apply _root_.cbpg_max_block_stepsize_def <;> assumption

#print axioms recovered_2
end

section

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

local notation "F" => composite_model_objective f (separableSum g)
local notation "Lmin" => cbpg_min_block_stepsize Li
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)
local notation "x0'" => hproblem.interior_effective_domain_point x0
local notation "x[" k "]" =>
  cyclic_block_proximal_gradient_method hproblem x0' k
local notation "x[" k "," i "]" =>
  cyclic_block_proximal_gradient_inner_iterate hproblem x[k] i

                                                                                                
                       

lemma recovered_3
    (k : ℕ) (j : Fin p) :
    x[k, j.1] - x[k, j.1 + 1] =
      Pi.single j (x[k, j.1] j - x[k, j.1 + 1] j) := by
  first
  | exact _root_.cbpg_stage_difference_single
  | exact _root_.cbpg_stage_difference_single (k := k) (j := j)
  | solve | apply _root_.cbpg_stage_difference_single <;> assumption
  | solve | symm; apply _root_.cbpg_stage_difference_single <;> assumption

#print axioms recovered_3

lemma recovered_4
    (k : ℕ) (j : Fin p) :
    ‖x[k, j.1] - x[k, j.1 + 1]‖ =
      ‖x[k, j.1] j - x[k, j.1 + 1] j‖ := by
  first
  | exact _root_.cbpg_auxiliary_step_norm_eq_block_norm
  | exact _root_.cbpg_auxiliary_step_norm_eq_block_norm (k := k) (j := j)
  | solve | apply _root_.cbpg_auxiliary_step_norm_eq_block_norm <;> assumption
  | solve | symm; apply _root_.cbpg_auxiliary_step_norm_eq_block_norm <;> assumption

#print axioms recovered_4

lemma recovered_5
    (k : ℕ) (j : Fin p) :
    toPiLp x[k, j.1] - toPiLp x[k, j.1 + 1] =
      PiLp.single (2 : ENNReal) j (x[k, j.1] j - x[k, j.1 + 1] j) := by
  first
  | exact _root_.cbpg_stage_difference_toPiLp_single
  | exact _root_.cbpg_stage_difference_toPiLp_single (k := k) (j := j)
  | solve | apply _root_.cbpg_stage_difference_toPiLp_single <;> assumption
  | solve | symm; apply _root_.cbpg_stage_difference_toPiLp_single <;> assumption

#print axioms recovered_5

lemma recovered_6
    (k : ℕ)
    (hxk : x[k] ∈ effective_domain (separableSum g))
    (m : ℕ) (hm : m ≤ p) :
    x[k, m] ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate
  | exact _root_.cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate (k := k) (hxk := hxk) (m := m) (hm := hm)
  | solve | apply _root_.cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate <;> assumption
  | solve | symm; apply _root_.cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate <;> assumption

#print axioms recovered_6

lemma recovered_7
    (k : ℕ) (m : ℕ) (hm : m ≤ p) :
    x[k, m] ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_auxiliary_iterate_mem_effective_domain
  | exact _root_.cbpg_auxiliary_iterate_mem_effective_domain (k := k) (m := m) (hm := hm)
  | solve | apply _root_.cbpg_auxiliary_iterate_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.cbpg_auxiliary_iterate_mem_effective_domain <;> assumption

#print axioms recovered_7

lemma recovered_8
    (k : ℕ) :
    toPiLp x[k] - toPiLp x[k + 1] =
      Finset.sum (Finset.range p) (fun n ↦ toPiLp x[k, n] - toPiLp x[k, n + 1]) := by
  first
  | exact _root_.cbpg_outer_step_toPiLp_eq_sum_stage_differences
  | exact _root_.cbpg_outer_step_toPiLp_eq_sum_stage_differences (k := k)
  | solve | apply _root_.cbpg_outer_step_toPiLp_eq_sum_stage_differences <;> assumption
  | solve | symm; apply _root_.cbpg_outer_step_toPiLp_eq_sum_stage_differences <;> assumption

#print axioms recovered_8

lemma recovered_9
    (k : ℕ) :
    ‖toPiLp x[k] - toPiLp x[k + 1]‖ ^ (2 : ℕ) =
      Finset.sum Finset.univ (fun j : Fin p ↦ ‖x[k, j.1] - x[k, j.1 + 1]‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm
  | exact _root_.cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm (k := k)
  | solve | apply _root_.cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm <;> assumption
  | solve | symm; apply _root_.cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm <;> assumption

#print axioms recovered_9

theorem recovered_10
    (k : ℕ) (j : Fin p) :
    F x[k, j.1] - F x[k, j.1 + 1] ≥
      ((((1 : ℝ) / (2 * (Li j : ℝ))) *
          ‖G[Li j; (hproblem.toIsBlockProximalGradientProblem)] x[k, j.1] j‖ ^
            (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.cbpg_auxiliary_sufficient_decrease_gradient_mapping
  | exact _root_.cbpg_auxiliary_sufficient_decrease_gradient_mapping (k := k) (j := j)
  | solve | apply _root_.cbpg_auxiliary_sufficient_decrease_gradient_mapping <;> assumption
  | solve | symm; apply _root_.cbpg_auxiliary_sufficient_decrease_gradient_mapping <;> assumption

#print axioms recovered_10

theorem recovered_11
    (k : ℕ) (j : Fin p) :
    F x[k, j.1] - F x[k, j.1 + 1] ≥
      ((((Li j : ℝ) / 2) *
          ‖x[k, j.1] - x[k, j.1 + 1]‖ ^
            (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.cbpg_auxiliary_sufficient_decrease_step_norm
  | exact _root_.cbpg_auxiliary_sufficient_decrease_step_norm (k := k) (j := j)
  | solve | apply _root_.cbpg_auxiliary_sufficient_decrease_step_norm <;> assumption
  | solve | symm; apply _root_.cbpg_auxiliary_sufficient_decrease_step_norm <;> assumption

#print axioms recovered_11

lemma recovered_12
    (k : ℕ) :
    F x[k] ≠ ⊤ ∧ F x[k] ≠ ⊥ := by
  first
  | exact _root_.cbpg_objective_value_finite
  | exact _root_.cbpg_objective_value_finite (k := k)
  | solve | apply _root_.cbpg_objective_value_finite <;> assumption
  | solve | symm; apply _root_.cbpg_objective_value_finite <;> assumption

#print axioms recovered_12

lemma recovered_13
    (k n : ℕ) (hn : n ≤ p) :
    (Finset.sum (Finset.range n)
        (fun m ↦
          if hm : m < p then
            ((((Li ⟨m, hm⟩ : ℝ) / 2) *
                ‖x[k, m] - x[k, m + 1]‖ ^ (2 : ℕ) : ℝ) : EReal)
          else 0)) +
        F x[k, n] ≤
      F x[k] := by
  first
  | exact _root_.cbpg_outer_cycle_partial_additive_telescope
  | exact _root_.cbpg_outer_cycle_partial_additive_telescope (k := k) (n := n) (hn := hn)
  | solve | apply _root_.cbpg_outer_cycle_partial_additive_telescope <;> assumption
  | solve | symm; apply _root_.cbpg_outer_cycle_partial_additive_telescope <;> assumption

#print axioms recovered_13

lemma recovered_14
    (k : ℕ) :
    (Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((((Li j : ℝ) / 2) *
              ‖x[k, j.1] - x[k, j.1 + 1]‖ ^ (2 : ℕ) : ℝ) : EReal))) +
        F x[k + 1] ≤
      F x[k] := by
  first
  | exact _root_.cbpg_outer_cycle_additive_telescope
  | exact _root_.cbpg_outer_cycle_additive_telescope (k := k)
  | solve | apply _root_.cbpg_outer_cycle_additive_telescope <;> assumption
  | solve | symm; apply _root_.cbpg_outer_cycle_additive_telescope <;> assumption

#print axioms recovered_14

lemma recovered_15
    [Nonempty (Fin p)]
    (k : ℕ) :
    ((Lmin : ℝ) / 2) * ‖toPiLp x[k] - toPiLp x[k + 1]‖ ^ (2 : ℕ) ≤
      Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((Li j : ℝ) / 2) * ‖x[k, j.1] - x[k, j.1 + 1]‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.cbpg_outer_cycle_real_coefficient_bound
  | exact _root_.cbpg_outer_cycle_real_coefficient_bound (k := k)
  | solve | apply _root_.cbpg_outer_cycle_real_coefficient_bound <;> assumption
  | solve | symm; apply _root_.cbpg_outer_cycle_real_coefficient_bound <;> assumption

#print axioms recovered_15

lemma recovered_16
    [Nonempty (Fin p)]
    (k : ℕ) :
    ((((Lmin : ℝ) / 2) *
        ‖toPiLp x[k] - toPiLp x[k + 1]‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((((Li j : ℝ) / 2) *
              ‖x[k, j.1] - x[k, j.1 + 1]‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
  first
  | exact _root_.cbpg_outer_cycle_ereal_coefficient_bound
  | exact _root_.cbpg_outer_cycle_ereal_coefficient_bound (k := k)
  | solve | apply _root_.cbpg_outer_cycle_ereal_coefficient_bound <;> assumption
  | solve | symm; apply _root_.cbpg_outer_cycle_ereal_coefficient_bound <;> assumption

#print axioms recovered_16

theorem recovered_17
    [Nonempty (Fin p)]
    (k : ℕ) :
    F x[k] - F x[k + 1] ≥
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp x[k] - toPiLp x[k + 1]‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.cbpg_sufficient_decrease_outer_step
  | exact _root_.cbpg_sufficient_decrease_outer_step (k := k)
  | solve | apply _root_.cbpg_sufficient_decrease_outer_step <;> assumption
  | solve | symm; apply _root_.cbpg_sufficient_decrease_outer_step <;> assumption

#print axioms recovered_17
end

end


end


end Recovery_F_ebd4d572512b0b9abb254dbc
