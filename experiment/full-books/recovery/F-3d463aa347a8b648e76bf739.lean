import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_34
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_5
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3d463aa347a8b648e76bf739







                                                                               

open scoped BigOperators TwoSidedSoftThreshold

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

  
                                                                                                
                                                                                           
           

                                                              
                                                                                          
                                                                                                
                                                                                                
                                           
                                                                                                
                                                                                             
                                                                               
                                                         

                                                                                              
                                                                                                  
                                                                                                  
                
  

variable (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ)

                                                                                                
                                                                                               
                                                                                               
                                                                                             
                                 

def recovered_0
    (x : E) : NNReal → ℝ :=
  fun lam ↦ (∑ i, (ω i : ℝ) * |𝓢[(fun i ↦ lam * ω i), α] x i|) - β


example : @recovered_0 = (by first | exact @_root_.weightedL1BoxProjectionRootFunction | (apply _root_.weightedL1BoxProjectionRootFunction <;> assumption) | (intros; apply _root_.weightedL1BoxProjectionRootFunction <;> assumption)) := rfl
#print axioms recovered_0
section

variable (x : E)

                                                                                              
                                  
local notation "φ" => weightedL1BoxProjectionRootFunction ω α β x
local notation "C" => weighted_l1_box_constraint_set ω α β

                                                                                           
          

lemma recovered_1
    (μ : NNReal) (t : ℝ) :
    |𝒯[(μ : ℝ)] t| = max (|t| - (μ : ℝ)) 0 := by
  first
  | exact _root_.abs_soft_thresholding_eq_posPart_sub
  | exact _root_.abs_soft_thresholding_eq_posPart_sub (μ := μ) (t := t)
  | solve | apply _root_.abs_soft_thresholding_eq_posPart_sub <;> assumption
  | solve | symm; apply _root_.abs_soft_thresholding_eq_posPart_sub <;> assumption

#print axioms recovered_1

lemma recovered_2
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) (i : ι) :
    |𝓢[ω, α] x i| =
      if hα : α i = ⊤ then
        max (|x i| - (ω i : ℝ)) 0
      else
        ((Set.projIcc 0 (α i).toReal (by positivity)
            (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) := by
  first
  | exact _root_.abs_twoSidedSoftThreshold_apply_eq_clipped_radius
  | exact _root_.abs_twoSidedSoftThreshold_apply_eq_clipped_radius (ω := ω) (α := α) (x := x) (i := i)
  | solve | apply _root_.abs_twoSidedSoftThreshold_apply_eq_clipped_radius <;> assumption
  | solve | symm; apply _root_.abs_twoSidedSoftThreshold_apply_eq_clipped_radius <;> assumption

#print axioms recovered_2

lemma recovered_3
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) :
    ∀ i, ENNReal.ofReal |𝓢[ω, α] x i| ≤ α i := by
  first
  | exact _root_.twoSidedSoftThreshold_mem_effective_box
  | exact _root_.twoSidedSoftThreshold_mem_effective_box (ω := ω) (α := α) (x := x)
  | solve | apply _root_.twoSidedSoftThreshold_mem_effective_box <;> assumption
  | solve | symm; apply _root_.twoSidedSoftThreshold_mem_effective_box <;> assumption

#print axioms recovered_3

lemma recovered_4
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) (i : ι) :
    Antitone (fun lam : NNReal ↦ |𝓢[(fun j ↦ lam * ω j), α] x i|) := by
  first
  | exact _root_.abs_twoSidedSoftThreshold_apply_antitone
  | exact _root_.abs_twoSidedSoftThreshold_apply_antitone (ω := ω) (α := α) (x := x) (i := i)
  | solve | apply _root_.abs_twoSidedSoftThreshold_apply_antitone <;> assumption
  | solve | symm; apply _root_.abs_twoSidedSoftThreshold_apply_antitone <;> assumption

#print axioms recovered_4

lemma recovered_5
    (ω : ι → NNReal) (α : ι → ENNReal) (y : E) :
    y ∈ effective_domain (weighted_l1_box_penalty ω α) ↔
      ∀ i, ENNReal.ofReal |y i| ≤ α i := by
  first
  | exact _root_.mem_effective_domain_weighted_l1_box_penalty_iff
  | exact _root_.mem_effective_domain_weighted_l1_box_penalty_iff (ω := ω) (α := α) (y := y)
  | solve | apply _root_.mem_effective_domain_weighted_l1_box_penalty_iff <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_weighted_l1_box_penalty_iff <;> assumption

#print axioms recovered_5

lemma recovered_6
    (ω : ι → NNReal) (α : ι → ENNReal) {y : E}
    (hy : y ∈ effective_domain (weighted_l1_box_penalty ω α)) :
    weighted_l1_box_penalty ω α y =
      ((∑ i, (ω i : ℝ) * |y i| : ℝ) : EReal) := by
  first
  | exact _root_.weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain
  | exact _root_.weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain (ω := ω) (α := α) (y := y) (hy := hy)
  | solve | apply _root_.weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain <;> assumption

#print axioms recovered_6

lemma recovered_7
    (ω : ι → NNReal) (α : ι → ENNReal) :
    weighted_l1_box_penalty (fun _ ↦ (0 : NNReal)) α =
      extendedIndicator (effective_domain (weighted_l1_box_penalty ω α)) := by
  first
  | exact _root_.weighted_l1_box_penalty_zero_weights
  | exact _root_.weighted_l1_box_penalty_zero_weights (ω := ω) (α := α)
  | solve | apply _root_.weighted_l1_box_penalty_zero_weights <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_penalty_zero_weights <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    IsProperExtendedRealFunction (weighted_l1_box_penalty ω α) ∧
      LowerSemicontinuous (weighted_l1_box_penalty ω α) ∧
      is_convex_function (weighted_l1_box_penalty ω α) := by
  first
  | exact _root_.weighted_l1_box_penalty_proper_closed_convex
  | solve | apply _root_.weighted_l1_box_penalty_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_penalty_proper_closed_convex <;> assumption

#print axioms recovered_8

lemma recovered_9
    (lam : NNReal) (hlam : 0 < lam) :
    ((lam : EReal) • weighted_l1_box_penalty ω α) =
      weighted_l1_box_penalty (fun i ↦ lam * ω i) α := by
  first
  | exact _root_.smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos
  | exact _root_.smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos (lam := lam) (hlam := hlam)
  | solve | apply _root_.smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos <;> assumption
  | solve | symm; apply _root_.smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos <;> assumption

#print axioms recovered_9

theorem recovered_10
    (x : E) (lam : NNReal) (hlam : 0 < lam) :
    level_set_projection_residual (weighted_l1_box_penalty ω α) β x lam =
      (weightedL1BoxProjectionRootFunction ω α β x lam : EReal) := by
  first
  | exact _root_.weightedL1BoxProjectionRootFunction_eq_residual_of_pos
  | exact _root_.weightedL1BoxProjectionRootFunction_eq_residual_of_pos (x := x) (lam := lam) (hlam := hlam)
  | solve | apply _root_.weightedL1BoxProjectionRootFunction_eq_residual_of_pos <;> assumption
  | solve | symm; apply _root_.weightedL1BoxProjectionRootFunction_eq_residual_of_pos <;> assumption

#print axioms recovered_10

theorem recovered_11
    (x : E)
    : AntitoneOn (weightedL1BoxProjectionRootFunction ω α β x) (Set.Ioi 0) := by
  first
  | exact _root_.weightedL1BoxProjectionRootFunction_antitoneOn_pos
  | exact _root_.weightedL1BoxProjectionRootFunction_antitoneOn_pos (x := x)
  | solve | apply _root_.weightedL1BoxProjectionRootFunction_antitoneOn_pos <;> assumption
  | solve | symm; apply _root_.weightedL1BoxProjectionRootFunction_antitoneOn_pos <;> assumption

#print axioms recovered_11

theorem recovered_12
    (x : E)
    : Antitone (weightedL1BoxProjectionRootFunction ω α β x) := by
  first
  | exact _root_.weightedL1BoxProjectionRootFunction_antitone
  | exact _root_.weightedL1BoxProjectionRootFunction_antitone (x := x)
  | solve | apply _root_.weightedL1BoxProjectionRootFunction_antitone <;> assumption
  | solve | symm; apply _root_.weightedL1BoxProjectionRootFunction_antitone <;> assumption

#print axioms recovered_12

theorem recovered_13
    (x : E) (hres : weightedL1BoxProjectionRootFunction ω α β x 0 ≤ 0) :
    P[C] x =
      {𝓢[(fun _ ↦ 0), α] x} := by
  first
  | exact _root_.projection_mapping_eq_singleton_of_residual_nonpos
  | exact _root_.projection_mapping_eq_singleton_of_residual_nonpos (x := x) (hres := hres)
  | solve | apply _root_.projection_mapping_eq_singleton_of_residual_nonpos <;> assumption
  | solve | symm; apply _root_.projection_mapping_eq_singleton_of_residual_nonpos <;> assumption

#print axioms recovered_13

theorem recovered_14
    (x : E) (lam : NNReal)
    (hactive : 0 < weightedL1BoxProjectionRootFunction ω α β x 0)
    (hroot : weightedL1BoxProjectionRootFunction ω α β x lam = 0) :
    P[C] x =
      {𝓢[(fun i ↦ lam * ω i), α] x} := by
  first
  | exact _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root
  | exact _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root (x := x) (lam := lam) (hactive := hactive) (hroot := hroot)
  | solve | apply _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root <;> assumption
  | solve | symm; apply _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root <;> assumption

#print axioms recovered_14

theorem recovered_15
    (x : E) (lam : NNReal)
    (hroot : 0 < weightedL1BoxProjectionRootFunction ω α β x 0 →
      weightedL1BoxProjectionRootFunction ω α β x lam = 0) :
    P[C] x =
      {if weightedL1BoxProjectionRootFunction ω α β x 0 ≤ 0 then
        𝓢[(fun _ ↦ 0), α] x
      else
        𝓢[(fun i ↦ lam * ω i), α] x} := by
  first
  | exact _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_piecewise
  | exact _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_piecewise (x := x) (lam := lam) (hroot := hroot)
  | solve | apply _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_piecewise <;> assumption
  | solve | symm; apply _root_.projection_mapping_weighted_l1_box_constraint_set_eq_singleton_piecewise <;> assumption

#print axioms recovered_15
end

end


end


end Recovery_F_3d463aa347a8b648e76bf739
