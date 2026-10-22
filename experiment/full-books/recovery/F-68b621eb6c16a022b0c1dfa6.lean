import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Corollary_10_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_10
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_14
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_7
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_68b621eb6c16a022b0c1dfa6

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

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

local notation "F" => composite_model_objective f g

set_option quotPrecheck false in
local notation:max "G[" L "]" => G[L, f, g]

                                                                            

                                                                                          
                                                                                              
                                                          
                                                                                       
                                                                                 
                                                                                             
                                           
                                                                                          
                                                                                    
                                                                  

       
                                                                                                
               
                                                                                                
                                                                                            
         
                                                                                        
                                                           

section SufficientDecreaseRule

variable {x : ℕ → E} {L : ℕ → PosReal}
variable (htraj : is_proximal_gradient_trajectory f g x L)
variable (hrule :
  (∃ barL : ProximalGradientConstantStepsizeParameter Lf,
      L = Function.const ℕ (barL : PosReal)) ∨
    ∃ s : PosReal, ∃ γ : ProximalGradientBacktrackingDecreaseFraction,
      ∃ η : ProximalGradientBacktrackingGrowthFactor,
        uses_proximal_gradient_backtracking_B1_rule
          f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)

include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain htraj hrule

omit hrule in
                                                                                    
                                                                             

lemma recovered_0
    (k : ℕ) :
    x (k + 1) ∈ effective_domain g := by
  first
  | exact _root_.proximal_gradient_positive_iterate_mem_effective_domain_g
  | exact _root_.proximal_gradient_positive_iterate_mem_effective_domain_g (k := k)
  | solve | apply _root_.proximal_gradient_positive_iterate_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_positive_iterate_mem_effective_domain_g <;> assumption

#print axioms recovered_0
alias «proximal_gradient_positive_iterate_mem_effective_domain_g» := recovered_0
omit hf_effective_domain_convex hf_toReal_smooth_on_interior_effective_domain htraj hrule in
                                                                                               
                                         

lemma recovered_1
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    F xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.proximal_gradient_objective_eq_real_of_mem_effective_domain_g
  | exact _root_.proximal_gradient_objective_eq_real_of_mem_effective_domain_g (xPoint := xPoint) (hxPoint := hxPoint)
  | solve | apply _root_.proximal_gradient_objective_eq_real_of_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_objective_eq_real_of_mem_effective_domain_g <;> assumption

#print axioms recovered_1
alias «proximal_gradient_objective_eq_real_of_mem_effective_domain_g» := recovered_1
omit hrule in
                                                                                           
                                                                         

lemma recovered_2
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    F (x k) - F (x (k + 1)) =
      (((((F (x k)).toReal - (F (x (k + 1))).toReal : ℝ))) : EReal) := by
  first
  | exact _root_.ProximalGradient.objective_gap_eq_coe_sub_toReal
  | exact _root_.ProximalGradient.objective_gap_eq_coe_sub_toReal (k := k) (hxkg := hxkg)
  | solve | apply _root_.ProximalGradient.objective_gap_eq_coe_sub_toReal <;> assumption
  | solve | symm; apply _root_.ProximalGradient.objective_gap_eq_coe_sub_toReal <;> assumption

#print axioms recovered_2
alias «proximal_gradient_objective_gap_eq_coe_sub_toReal_of_mem_effective_domain_g» := recovered_2
omit hrule in
                                                                                               
                                                                                  

lemma recovered_3
    {k : ℕ} (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      F (x k) - F (x (k + 1)) ≥ ((gap : ℝ) : EReal))
    (hgap_nonneg : 0 ≤ gap) :
    F (x (k + 1)) ≤ F (x k) := by
  first
  | exact _root_.proximal_gradient_objective_step_le_of_mem_effective_domain_g
  | exact _root_.proximal_gradient_objective_step_le_of_mem_effective_domain_g (k := k) (hxkg := hxkg) (gap := gap) (hgap := hgap) (hgap_nonneg := hgap_nonneg)
  | solve | apply _root_.proximal_gradient_objective_step_le_of_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_objective_step_le_of_mem_effective_domain_g <;> assumption

#print axioms recovered_3
alias «proximal_gradient_objective_step_le_of_mem_effective_domain_g» := recovered_3
omit hrule in
                                                                                               
                                                                                           

lemma recovered_4
    {k : ℕ} (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      F (x k) - F (x (k + 1)) ≥ ((gap : ℝ) : EReal))
    (hgap_pos : 0 < gap) :
    F (x (k + 1)) < F (x k) := by
  first
  | exact _root_.proximal_gradient_objective_step_lt_of_mem_effective_domain_g
  | exact _root_.proximal_gradient_objective_step_lt_of_mem_effective_domain_g (k := k) (hxkg := hxkg) (gap := gap) (hgap := hgap) (hgap_pos := hgap_pos)
  | solve | apply _root_.proximal_gradient_objective_step_lt_of_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_objective_step_lt_of_mem_effective_domain_g <;> assumption

#print axioms recovered_4
alias «proximal_gradient_objective_step_lt_of_mem_effective_domain_g» := recovered_4

theorem recovered_5 :
    Antitone (fun k ↦ F (x k)) := by
  first
  | exact _root_.proximal_gradient_objective_values_antitone
  | solve | apply _root_.proximal_gradient_objective_values_antitone <;> assumption
  | solve | symm; apply _root_.proximal_gradient_objective_values_antitone <;> assumption

#print axioms recovered_5
alias «proximal_gradient_objective_values_antitone» := recovered_5
section

variable [FiniteDimensional ℝ E]

omit hrule in
                                                                                              
                                               

lemma recovered_6
    (k : ℕ)
    (hzero : G[L k] (proximal_gradient_trajectory_iterate htraj k) = 0) :
    x (k + 1) = x k := by
  have hfixed :
      T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) =
        (proximal_gradient_trajectory_iterate htraj k : E) := by
                                                                                           
    rw [gradient_mapping_apply] at hzero
    rcases smul_eq_zero.mp hzero with hLzero | hsub
    · exact False.elim ((L k).2.ne' hLzero)
    · exact (sub_eq_zero.mp hsub).symm
                                                                                               
                    
  calc
    x (k + 1) = T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) := by
      exact proximal_gradient_trajectory_succ_eq_prox_grad_operator (f := f) (g := g) htraj k
    _ = (proximal_gradient_trajectory_iterate htraj k : E) := hfixed
    _ = x k := rfl
#print axioms recovered_6
alias «proximal_gradient_iterate_succ_eq_self_of_gradient_mapping_eq_zero» := recovered_6
omit hrule in
                                                                                        
                                                                          

lemma recovered_7
    (L0 : PosReal) (k : ℕ) :
    G[L0] (proximal_gradient_trajectory_iterate htraj k) = 0 ↔
      is_stationary_point f g (x k) := by
  first
  | exact _root_.proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
  | exact _root_.proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero (L0 := L0) (k := k)
  | solve | apply _root_.proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero <;> assumption
  | solve | symm; apply _root_.proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero <;> assumption

#print axioms recovered_7
alias «proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero» := recovered_7

theorem recovered_8
    (k : ℕ) :
    F (x (k + 1)) < F (x k) ↔
      ¬ is_stationary_point f g (x k) := by
  first
  | exact _root_.proximal_gradient_step_strict_decrease_iff_not_stationary
  | exact _root_.proximal_gradient_step_strict_decrease_iff_not_stationary (k := k)
  | solve | apply _root_.proximal_gradient_step_strict_decrease_iff_not_stationary <;> assumption
  | solve | symm; apply _root_.proximal_gradient_step_strict_decrease_iff_not_stationary <;> assumption

#print axioms recovered_8
alias «proximal_gradient_step_strict_decrease_iff_not_stationary» := recovered_8
end

end SufficientDecreaseRule

section LowerBound

variable {FOpt : ℝ}
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

set_option quotPrecheck false in
local notation "R[" htraj "; " d ", " k "]" =>
  best_achieved_function_value
    (fun y ↦ ‖G[d] y‖) (proximal_gradient_trajectory_iterate htraj) k

                                                                                               
                                                       

lemma recovered_9
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (d : PosReal) (k : ℕ) :
    (k + 1 : ℝ) * R[htraj; d, k] ^ (2 : ℕ) ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦ ‖G[d] (proximal_gradient_trajectory_iterate htraj n)‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.best_residual_sq_mul_prefix_length_le_sum
  | exact _root_.best_residual_sq_mul_prefix_length_le_sum (x := x) (L := L) (htraj := htraj) (d := d) (k := k)
  | solve | apply _root_.best_residual_sq_mul_prefix_length_le_sum <;> assumption
  | solve | symm; apply _root_.best_residual_sq_mul_prefix_length_le_sum <;> assumption

#print axioms recovered_9
alias «best_residual_sq_mul_prefix_length_le_sum» := recovered_9

private lemma recovered_10
    {φ : ℕ → ℝ}
    (hanti : Antitone φ)
    (hbelow : BddBelow (Set.range φ)) :
    Filter.Tendsto (fun k ↦ φ k - φ (k + 1)) Filter.atTop (nhds 0) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.objective_gap_tendsto_zero_of_antitone_bddBelow")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.objective_gap_tendsto_zero_of_antitone_bddBelow") (φ := φ) (hanti := hanti) (hbelow := hbelow)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.objective_gap_tendsto_zero_of_antitone_bddBelow") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.objective_gap_tendsto_zero_of_antitone_bddBelow") <;> assumption

#print axioms recovered_10
alias «objective_gap_tendsto_zero_of_antitone_bddBelow» := recovered_10

lemma recovered_11
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    ((((F xPoint).toReal - FOpt : ℝ) : EReal)) =
      F xPoint - (FOpt : EReal) := by
  first
  | exact _root_.ProximalGradient.optimality_gap_eq_coe_sub_toReal
  | exact _root_.ProximalGradient.optimality_gap_eq_coe_sub_toReal (hf_ne_bot_local := hf_ne_bot_local) (hg_subset_local := hg_subset_local) (xPoint := xPoint) (hxPoint := hxPoint)
  | solve | apply _root_.ProximalGradient.optimality_gap_eq_coe_sub_toReal <;> assumption
  | solve | symm; apply _root_.ProximalGradient.optimality_gap_eq_coe_sub_toReal <;> assumption

#print axioms recovered_11
alias «proximal_gradient_objective_minus_FOpt_eq_coe_sub_toReal_of_mem_effective_domain_g» := recovered_11

lemma recovered_12
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    FOpt ≤ (F xPoint).toReal := by
  first
  | exact _root_.proximal_gradient_toReal_ge_FOpt_of_isGLB
  | exact _root_.proximal_gradient_toReal_ge_FOpt_of_isGLB (hFOpt := hFOpt) (hf_ne_bot_local := hf_ne_bot_local) (hg_subset_local := hg_subset_local) (xPoint := xPoint) (hxPoint := hxPoint)
  | solve | apply _root_.proximal_gradient_toReal_ge_FOpt_of_isGLB <;> assumption
  | solve | symm; apply _root_.proximal_gradient_toReal_ge_FOpt_of_isGLB <;> assumption

#print axioms recovered_12
alias «proximal_gradient_toReal_ge_FOpt_of_isGLB» := recovered_12

lemma recovered_13
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      F (x k) - F (x (k + 1)) ≥ ((gap : ℝ) : EReal)) :
    gap ≤ (F (x k)).toReal - (F (x (k + 1))).toReal := by
  first
  | exact _root_.proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g
  | exact _root_.proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g (hf_ne_bot_local := hf_ne_bot_local) (hf_effective_domain_convex_local := hf_effective_domain_convex_local) (hg_subset_local := hg_subset_local) (hf_smooth_local := hf_smooth_local) (x := x) (L := L) (htraj := htraj) (k := k) (hxkg := hxkg) (gap := gap) (hgap := hgap)
  | solve | apply _root_.proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g <;> assumption

#print axioms recovered_13
alias «proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g» := recovered_13

lemma recovered_14
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (k : ℕ) :
    x k ∈ effective_domain g := by
  first
  | exact _root_.proximal_gradient_backtracking_iterate_mem_effective_domain_g
  | exact _root_.proximal_gradient_backtracking_iterate_mem_effective_domain_g (x := x) (L := L) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (k := k)
  | solve | apply _root_.proximal_gradient_backtracking_iterate_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_iterate_mem_effective_domain_g <;> assumption

#print axioms recovered_14
alias «proximal_gradient_backtracking_iterate_mem_effective_domain_g» := recovered_14

lemma recovered_15
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x (Function.const ℕ barL))
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖G[barL] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) ≤
      (F (x k)).toReal - (F (x (k + 1))).toReal := by
  first
  | exact _root_.ProximalGradient.constant_step_sufficient_decrease_of_mem
  | exact _root_.ProximalGradient.constant_step_sufficient_decrease_of_mem (hf_ne_bot_local := hf_ne_bot_local) (hf_effective_domain_convex_local := hf_effective_domain_convex_local) (hg_subset_local := hg_subset_local) (hf_smooth_local := hf_smooth_local) (x := x) (barL := barL) (htraj := htraj) (k := k) (hxkg := hxkg)
  | solve | apply _root_.ProximalGradient.constant_step_sufficient_decrease_of_mem <;> assumption
  | solve | symm; apply _root_.ProximalGradient.constant_step_sufficient_decrease_of_mem <;> assumption

#print axioms recovered_15
alias «proximal_gradient_constant_stepsize_real_sufficient_decrease_of_mem_effective_domain_g» := recovered_15

lemma recovered_16
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x (Function.const ℕ barL))
    (k : ℕ) :
    (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖G[barL] (proximal_gradient_trajectory_iterate htraj (k + 1))‖ ^ (2 : ℕ) ≤
      (F (x (k + 1))).toReal - (F (x (k + 2))).toReal := by
  first
  | exact _root_.proximal_gradient_constant_stepsize_real_sufficient_decrease
  | exact _root_.proximal_gradient_constant_stepsize_real_sufficient_decrease (hf_ne_bot_local := hf_ne_bot_local) (hf_effective_domain_convex_local := hf_effective_domain_convex_local) (hg_subset_local := hg_subset_local) (hf_smooth_local := hf_smooth_local) (x := x) (barL := barL) (htraj := htraj) (k := k)
  | solve | apply _root_.proximal_gradient_constant_stepsize_real_sufficient_decrease <;> assumption
  | solve | symm; apply _root_.proximal_gradient_constant_stepsize_real_sufficient_decrease <;> assumption

#print axioms recovered_16
alias «proximal_gradient_constant_stepsize_real_sufficient_decrease» := recovered_16

lemma recovered_17
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (k : ℕ) :
    (γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) *
        ‖G[s] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) ≤
      (F (x k)).toReal - (F (x (k + 1))).toReal := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_real_sufficient_decrease
  | exact _root_.proximal_gradient_backtracking_B1_real_sufficient_decrease (hf_ne_bot_local := hf_ne_bot_local) (hf_effective_domain_convex_local := hf_effective_domain_convex_local) (hg_subset_local := hg_subset_local) (hf_smooth_local := hf_smooth_local) (x := x) (L := L) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (k := k)
  | solve | apply _root_.proximal_gradient_backtracking_B1_real_sufficient_decrease <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_real_sufficient_decrease <;> assumption

#print axioms recovered_17
alias «proximal_gradient_backtracking_B1_real_sufficient_decrease» := recovered_17

private lemma recovered_18
    (φ : ℕ → ℝ) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ φ n - φ (n + 1)) =
      φ 0 - φ (k + 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.proximal_gradient_real_objective_telescope")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.proximal_gradient_real_objective_telescope") (φ := φ) (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.proximal_gradient_real_objective_telescope") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.proximal_gradient_real_objective_telescope") <;> assumption

#print axioms recovered_18
alias «proximal_gradient_real_objective_telescope» := recovered_18

private lemma recovered_19
    {u : ℕ → E} {c : ℝ}
    (hc : 0 < c)
    (hscaled :
      Filter.Tendsto (fun k ↦ c * ‖u k‖ ^ (2 : ℕ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") (u := u) (c := c) (hc := hc) (hscaled := hscaled)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") <;> assumption

#print axioms recovered_19
alias «tendsto_zero_of_scaled_sq_norm_tendsto_zero» := recovered_19
include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain

omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                        
                                                                                                
                                                                                                
                  
                                                                                               
                                                                                     
                                                                                                

theorem recovered_20
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal)) :
    Filter.Tendsto
      (fun k ↦ G[barL] (proximal_gradient_trajectory_iterate htraj k))
      Filter.atTop (nhds 0) := by
  first
  | exact _root_.proximal_gradient_constant_stepsize_residual_tendsto_zero
  | exact _root_.proximal_gradient_constant_stepsize_residual_tendsto_zero (hf_ne_bot := hf_ne_bot) (hf_effective_domain_convex := hf_effective_domain_convex) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (barL := barL) (htraj := htraj) (hFOpt := hFOpt)
  | solve | apply _root_.proximal_gradient_constant_stepsize_residual_tendsto_zero <;> assumption
  | solve | symm; apply _root_.proximal_gradient_constant_stepsize_residual_tendsto_zero <;> assumption

#print axioms recovered_20
alias «proximal_gradient_constant_stepsize_residual_tendsto_zero» := recovered_20

theorem recovered_21
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal)) :
    Filter.Tendsto
      (fun k ↦ G[s] (proximal_gradient_trajectory_iterate htraj k))
      Filter.atTop (nhds 0) := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_residual_tendsto_zero
  | exact _root_.proximal_gradient_backtracking_B1_residual_tendsto_zero (hf_ne_bot := hf_ne_bot) (hf_effective_domain_convex := hf_effective_domain_convex) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (L := L) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (hFOpt := hFOpt)
  | solve | apply _root_.proximal_gradient_backtracking_B1_residual_tendsto_zero <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_residual_tendsto_zero <;> assumption

#print axioms recovered_21
alias «proximal_gradient_backtracking_B1_residual_tendsto_zero» := recovered_21
section

                                                                                              
                                                                                                 
                         
                                                                                               
                                                             
                                                                     
                                         

theorem recovered_22
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    (k : ℕ) :
    (((((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) * (k + 1 : ℝ) *
        R[htraj; barL, k] ^ (2 : ℕ) :
        ℝ) : EReal) ≤
      F (x 0) - (FOpt : EReal) := by
  first
  | exact _root_.ProximalGradient.constant_step_best_residual_bound
  | exact _root_.ProximalGradient.constant_step_best_residual_bound (hf_ne_bot := hf_ne_bot) (hf_effective_domain_convex := hf_effective_domain_convex) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (barL := barL) (htraj := htraj) (hFOpt := hFOpt) (k := k)
  | solve | apply _root_.ProximalGradient.constant_step_best_residual_bound <;> assumption
  | solve | symm; apply _root_.ProximalGradient.constant_step_best_residual_bound <;> assumption

#print axioms recovered_22
alias «proximal_gradient_constant_stepsize_best_residual_norm_sq_le_objective_gap» := recovered_22

theorem recovered_23
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    (k : ℕ) :
    (((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) *
        (k + 1 : ℝ) *
          R[htraj; s, k] ^ (2 : ℕ) :
        ℝ) : EReal) ≤
      F (x 0) - (FOpt : EReal) := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_best_residual_norm_sq_le_objective_gap
  | exact _root_.proximal_gradient_backtracking_B1_best_residual_norm_sq_le_objective_gap (hf_ne_bot := hf_ne_bot) (hf_effective_domain_convex := hf_effective_domain_convex) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (L := L) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (hFOpt := hFOpt) (k := k)
  | solve | apply _root_.proximal_gradient_backtracking_B1_best_residual_norm_sq_le_objective_gap <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_best_residual_norm_sq_le_objective_gap <;> assumption

#print axioms recovered_23
alias «proximal_gradient_backtracking_B1_best_residual_norm_sq_le_objective_gap» := recovered_23
end

section

variable [FiniteDimensional ℝ E]

omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                                
                                                                         

lemma recovered_24
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    ‖x (k + 1) - x k‖ =
      ‖G[L k] (proximal_gradient_trajectory_iterate htraj k)‖ / (L k : ℝ) := by
  first
  | exact _root_.proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize
  | exact _root_.proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize (x := x) (L := L) (htraj := htraj) (k := k)
  | solve | apply _root_.proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize <;> assumption
  | solve | symm; apply _root_.proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize <;> assumption

#print axioms recovered_24
alias «proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize» := recovered_24
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                      
                

lemma recovered_25
    {x : ℕ → E} {L : ℕ → PosReal}
    (hg_subset : effective_domain g ⊆ interior (effective_domain f))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_subset x L htraj s γ η)
    (k : ℕ) :
    (s : ℝ) ≤ (L k : ℝ) := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate
  | exact _root_.proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate (x := x) (L := L) (hg_subset := hg_subset) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (k := k)
  | solve | apply _root_.proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate <;> assumption

#print axioms recovered_25
alias «proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate» := recovered_25
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                           
                                           

lemma recovered_26
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (hres :
      Filter.Tendsto
        (fun k ↦ G[barL] (proximal_gradient_trajectory_iterate htraj k))
        Filter.atTop
        (nhds 0)) :
    Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0) := by
  first
  | exact _root_.proximal_gradient_constant_stepsize_step_tendsto_zero
  | exact _root_.proximal_gradient_constant_stepsize_step_tendsto_zero (x := x) (barL := barL) (htraj := htraj) (hres := hres)
  | solve | apply _root_.proximal_gradient_constant_stepsize_step_tendsto_zero <;> assumption
  | solve | symm; apply _root_.proximal_gradient_constant_stepsize_step_tendsto_zero <;> assumption

#print axioms recovered_26
alias «proximal_gradient_constant_stepsize_step_tendsto_zero» := recovered_26
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                                
                             

lemma recovered_27
    {x : ℕ → E} {L : ℕ → PosReal}
    (hg_subset : effective_domain g ⊆ interior (effective_domain f))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_subset x L htraj s γ η)
    (hres :
      Filter.Tendsto
        (fun k ↦ G[s] (proximal_gradient_trajectory_iterate htraj k))
        Filter.atTop
        (nhds 0)) :
    Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0) := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_step_tendsto_zero
  | exact _root_.proximal_gradient_backtracking_B1_step_tendsto_zero (x := x) (L := L) (hg_subset := hg_subset) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (hres := hres)
  | solve | apply _root_.proximal_gradient_backtracking_B1_step_tendsto_zero <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_step_tendsto_zero <;> assumption

#print axioms recovered_27
alias «proximal_gradient_backtracking_B1_step_tendsto_zero» := recovered_27
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                              
                                                                                                

lemma recovered_28
    {x : ℕ → E} {ψ : ℕ → ℕ} {xBar : E}
    (hψmono : StrictMono ψ)
    (hψtendsto : Filter.Tendsto (fun n ↦ x (ψ n)) Filter.atTop (nhds xBar))
    (hstep :
      Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ x (ψ n + 1)) Filter.atTop (nhds xBar) := by
  first
  | exact _root_.subseq_succ_tendsto_of_step_tendsto_zero
  | exact _root_.subseq_succ_tendsto_of_step_tendsto_zero (x := x) (ψ := ψ) (xBar := xBar) (hψmono := hψmono) (hψtendsto := hψtendsto) (hstep := hstep)
  | solve | apply _root_.subseq_succ_tendsto_of_step_tendsto_zero <;> assumption
  | solve | symm; apply _root_.subseq_succ_tendsto_of_step_tendsto_zero <;> assumption

#print axioms recovered_28
alias «subseq_succ_tendsto_of_step_tendsto_zero» := recovered_28
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                             
                                          

private lemma recovered_29
    {h : E → EReal} (hclosed : LowerSemicontinuous h) {z : ℕ → E} {xBar : E}
    (hz : Filter.Tendsto z Filter.atTop (nhds xBar)) :
    h xBar ≤ Filter.liminf (fun n ↦ h (z n)) Filter.atTop := by
  first
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence (h := h) (hclosed := hclosed) (z := z) (xBar := xBar) (hz := hz)
  | solve | apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption

#print axioms recovered_29
alias «lowerSemicontinuous_value_le_liminf_along_sequence» := recovered_29
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                               
                       

private lemma recovered_30
    {u : ℕ → EReal} {c : EReal} (huc : ∀ᶠ k in Filter.atTop, u k ≤ c) :
    Filter.liminf u Filter.atTop ≤ c := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.liminf_le_constant_of_eventually_le_ereal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.liminf_le_constant_of_eventually_le_ereal") (u := u) (c := c) (huc := huc)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.liminf_le_constant_of_eventually_le_ereal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.liminf_le_constant_of_eventually_le_ereal") <;> assumption

#print axioms recovered_30
alias «liminf_le_constant_of_eventually_le_ereal» := recovered_30
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                                 
                                                                         

lemma recovered_31
    {z : ℕ → E} {xBar : E} {c : ℝ}
    (hz : Filter.Tendsto z Filter.atTop (nhds xBar))
    (hupper : ∀ᶠ n in Filter.atTop, g (z n) ≤ (((c : ℝ) : EReal))) :
    xBar ∈ effective_domain g := by
  first
  | exact _root_.effective_domain_mem_of_tendsto_and_eventually_upper_bound
  | exact _root_.effective_domain_mem_of_tendsto_and_eventually_upper_bound (z := z) (xBar := xBar) (c := c) (hz := hz) (hupper := hupper)
  | solve | apply _root_.effective_domain_mem_of_tendsto_and_eventually_upper_bound <;> assumption
  | solve | symm; apply _root_.effective_domain_mem_of_tendsto_and_eventually_upper_bound <;> assumption

#print axioms recovered_31
alias «effective_domain_mem_of_tendsto_and_eventually_upper_bound» := recovered_31
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                                  
                                                                                         
                      

lemma recovered_32
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    {ψ : ℕ → ℕ} {xBar yRef : E} {C : ℝ}
    (hψtendsto : Filter.Tendsto (fun n ↦ x (ψ n)) Filter.atTop (nhds xBar))
    (hψsucc_tendsto : Filter.Tendsto (fun n ↦ x (ψ n + 1)) Filter.atTop (nhds xBar))
    (hyRef : yRef ∈ effective_domain g)
    (hL_bound : ∀ n, (L (ψ n) : ℝ) ≤ C) :
    ∃ B : ℝ, ∀ᶠ n in Filter.atTop, g (x (ψ n + 1)) ≤ (((B : ℝ) : EReal)) := by
  first
  | exact _root_.proximal_gradient_shifted_subseq_regularizer_eventually_le_const
  | exact _root_.proximal_gradient_shifted_subseq_regularizer_eventually_le_const (hf_ne_bot := hf_ne_bot) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (L := L) (htraj := htraj) (ψ := ψ) (xBar := xBar) (yRef := yRef) (C := C) (hψtendsto := hψtendsto) (hψsucc_tendsto := hψsucc_tendsto) (hyRef := hyRef) (hL_bound := hL_bound)
  | solve | apply _root_.proximal_gradient_shifted_subseq_regularizer_eventually_le_const <;> assumption
  | solve | symm; apply _root_.proximal_gradient_shifted_subseq_regularizer_eventually_le_const <;> assumption

#print axioms recovered_32
alias «proximal_gradient_shifted_subseq_regularizer_eventually_le_const» := recovered_32
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                               
                                                                       

lemma recovered_33
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    {ψ : ℕ → ℕ} {xBar yRef : E} {C : ℝ}
    (hψtendsto : Filter.Tendsto (fun n ↦ x (ψ n)) Filter.atTop (nhds xBar))
    (hψsucc_tendsto : Filter.Tendsto (fun n ↦ x (ψ n + 1)) Filter.atTop (nhds xBar))
    (hyRef : yRef ∈ effective_domain g)
    (hL_bound : ∀ n, (L (ψ n) : ℝ) ≤ C) :
    xBar ∈ effective_domain g := by
  first
  | exact _root_.proximal_gradient_cluster_point_mem_effective_domain_g
  | exact _root_.proximal_gradient_cluster_point_mem_effective_domain_g (hf_ne_bot := hf_ne_bot) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (L := L) (htraj := htraj) (ψ := ψ) (xBar := xBar) (yRef := yRef) (C := C) (hψtendsto := hψtendsto) (hψsucc_tendsto := hψsucc_tendsto) (hyRef := hyRef) (hL_bound := hL_bound)
  | solve | apply _root_.proximal_gradient_cluster_point_mem_effective_domain_g <;> assumption
  | solve | symm; apply _root_.proximal_gradient_cluster_point_mem_effective_domain_g <;> assumption

#print axioms recovered_33
alias «proximal_gradient_cluster_point_mem_effective_domain_g» := recovered_33
omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
                                                                                               
                                                                                                  
                 

lemma recovered_34
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (d : PosReal) {xBar : E}
    (hxBar : MapClusterPt xBar Filter.atTop x)
    (hxBar_int : xBar ∈ interior (effective_domain f))
    (hres :
      Filter.Tendsto
        (fun k ↦ G[d] (proximal_gradient_trajectory_iterate htraj k))
        Filter.atTop
        (nhds 0)) :
    G[d] ⟨xBar, hxBar_int⟩ = 0 := by
  first
  | exact _root_.cluster_point_gradient_mapping_eq_zero_of_lipschitz
  | exact _root_.cluster_point_gradient_mapping_eq_zero_of_lipschitz (hf_ne_bot := hf_ne_bot) (hf_effective_domain_convex := hf_effective_domain_convex) (hg_effective_domain_subset_interior_f_effective_domain := hg_effective_domain_subset_interior_f_effective_domain) (hf_toReal_smooth_on_interior_effective_domain := hf_toReal_smooth_on_interior_effective_domain) (x := x) (L := L) (htraj := htraj) (d := d) (xBar := xBar) (hxBar := hxBar) (hxBar_int := hxBar_int) (hres := hres)
  | solve | apply _root_.cluster_point_gradient_mapping_eq_zero_of_lipschitz <;> assumption
  | solve | symm; apply _root_.cluster_point_gradient_mapping_eq_zero_of_lipschitz <;> assumption

#print axioms recovered_34
alias «cluster_point_gradient_mapping_eq_zero_of_lipschitz» := recovered_34

theorem recovered_35
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    {xBar : E} (hxBar : MapClusterPt xBar Filter.atTop x) :
    is_stationary_point f g xBar := by
  first
  | exact _root_.proximal_gradient_constant_stepsize_cluster_point_is_stationary
  | exact _root_.proximal_gradient_constant_stepsize_cluster_point_is_stationary (x := x) (barL := barL) (htraj := htraj) (hFOpt := hFOpt) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.proximal_gradient_constant_stepsize_cluster_point_is_stationary <;> assumption
  | solve | symm; apply _root_.proximal_gradient_constant_stepsize_cluster_point_is_stationary <;> assumption

#print axioms recovered_35
alias «proximal_gradient_constant_stepsize_cluster_point_is_stationary» := recovered_35

theorem recovered_36
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    {xBar : E} (hxBar : MapClusterPt xBar Filter.atTop x) :
    is_stationary_point f g xBar := by
  first
  | exact _root_.proximal_gradient_backtracking_B1_cluster_point_is_stationary
  | exact _root_.proximal_gradient_backtracking_B1_cluster_point_is_stationary (x := x) (L := L) (htraj := htraj) (s := s) (γ := γ) (η := η) (hB1 := hB1) (hFOpt := hFOpt) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.proximal_gradient_backtracking_B1_cluster_point_is_stationary <;> assumption
  | solve | symm; apply _root_.proximal_gradient_backtracking_B1_cluster_point_is_stationary <;> assumption

#print axioms recovered_36
alias «proximal_gradient_backtracking_B1_cluster_point_is_stationary» := recovered_36
end

end LowerBound

end

end



end Recovery_F_68b621eb6c16a022b0c1dfa6
