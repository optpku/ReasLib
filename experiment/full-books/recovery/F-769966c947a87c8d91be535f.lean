import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_46
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_769966c947a87c8d91be535f





                                                                               

noncomputable section

universe u

open scoped BigOperators

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} [NeZero m]
variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt L : ℝ}
variable (xSel : (Fin m → NNReal) → {x // x ∈ X}) (lam0 : Fin m → NNReal)

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "γ" => fun n : ℕ ↦ (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)

local notation "xSeq" =>
  dual_projected_subgradient_primal_iterate X g xSel γ lam0

local notation "constraintSeq" =>
  fun n ↦ dual_projected_subgradient_constraint_vector g (xSeq n : E)

local notation "fullAvg" =>
  dual_projected_subgradient_full_average_iterate (X := X) (g := g) xSel γ lam0

local notation "gVec" => fun x i ↦ g i x

                                                                                           
                                                                                               
                                                                                                
                                                                                                  
                                                                              
                                                                                              
                                                                                            
                                                                              
                                                                                            
                                                                                          
          

                           
                                                                            
                                                                                              
                                                                                                
                                                                                              
                                                                                         
             
                                                                                            
              

lemma recovered_0 (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ (γ n) ^ (2 : ℕ)) =
      harmonicPrefixSum k := by
  first
  | exact _root_.dynamicGammaSqSum_eq_harmonicPrefixSum
  | exact _root_.dynamicGammaSqSum_eq_harmonicPrefixSum (k := k)
  | solve | apply _root_.dynamicGammaSqSum_eq_harmonicPrefixSum <;> assumption

#print axioms recovered_0

lemma recovered_1 (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) γ = inverseSqrtPrefixSum k := by
  first
  | exact _root_.dynamicGammaSum_eq_inverseSqrtPrefixSum
  | exact _root_.dynamicGammaSum_eq_inverseSqrtPrefixSum (k := k)
  | solve | apply _root_.dynamicGammaSum_eq_inverseSqrtPrefixSum <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hL : 0 ≤ L) (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    (L / 2) *
        (D + Finset.sum (Finset.range (k + 1)) (fun n ↦ (γ n) ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) γ ≤
      (L / 2) * (D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.scaledDynamicRatioLeLogBound
  | exact _root_.scaledDynamicRatioLeLogBound (hL := hL) (D := D) (hD := hD) (k := k)
  | solve | apply _root_.scaledDynamicRatioLeLogBound <;> assumption

#print axioms recovered_2

lemma recovered_3
    {k : ℕ} (hactive : ∀ n : Fin (k + 1), constraintSeq n ≠ 0) :
    fullAvg k =
      (Finset.Icc 0 k).centerMass
        (fun n ↦ γ n / ‖constraintSeq n‖)
        (fun n ↦ (xSeq n : E)) := by
  first
  | exact _root_.fullAverage_eq_centerMass_of_activeWindow
  | exact _root_.fullAverage_eq_centerMass_of_activeWindow (k := k) (hactive := hactive)
  | solve | apply _root_.fullAverage_eq_centerMass_of_activeWindow <;> assumption

#print axioms recovered_3

lemma recovered_4
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    {k : ℕ} :
    fullAvg k ∈ X := by
  first
  | exact _root_.fullAverage_mem
  | exact _root_.fullAverage_mem (h_problem := h_problem) (h_admissible := h_admissible) (k := k)
  | solve | apply _root_.fullAverage_mem <;> assumption

#print axioms recovered_4

lemma recovered_5
    {x : E} {lam : Λ} (hLam : lam ∈ dual_problem_feasible_set m) :
    ∑ i, lam i * g i x ≤ ‖lam‖ * positive_constraint_violation gVec x := by
  first
  | exact _root_.dualFeasiblePairing_le_positiveConstraintViolation
  | exact _root_.dualFeasiblePairing_le_positiveConstraintViolation (x := x) (lam := lam) (hLam := hLam)
  | solve | apply _root_.dualFeasiblePairing_le_positiveConstraintViolation <;> assumption

#print axioms recovered_5

lemma recovered_6
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    {x : E} (hx : x ∈ X) :
    let α := (f xBar - fOpt) / strict_feasibility_margin g xBar
    0 ≤ f x - fOpt + α * positive_constraint_violation gVec x := by
  first
  | exact _root_.zero_le_objectiveGap_add_slaterRatio_mul_positiveConstraintViolation
  | exact _root_.zero_le_objectiveGap_add_slaterRatio_mul_positiveConstraintViolation (h_problem := h_problem) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (x := x) (hx := hx)
  | solve | apply _root_.zero_le_objectiveGap_add_slaterRatio_mul_positiveConstraintViolation <;> assumption

#print axioms recovered_6

lemma recovered_7
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {k : ℕ} (hk : 1 ≤ k) :
    f (fullAvg k) - fOpt ≤
      (L / 2) *
        (‖dual_projected_subgradient_multiplier_vector lam0‖ ^ (2 : ℕ) +
            1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.fullAverageObjectiveGapLeLogOverSqrtBase
  | exact _root_.fullAverageObjectiveGapLeLogOverSqrtBase (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (k := k) (hk := hk)
  | solve | apply _root_.fullAverageObjectiveGapLeLogOverSqrtBase <;> assumption

#print axioms recovered_7

lemma recovered_8
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hAlpha : 0 < (f xBar - fOpt) / strict_feasibility_margin g xBar)
    {k : ℕ} (hk : 1 ≤ k) :
    let α := (f xBar - fOpt) / strict_feasibility_margin g xBar
    f (fullAvg k) - fOpt + 2 * α * positive_constraint_violation gVec (fullAvg k) ≤
      (L / 2) *
        ((‖dual_projected_subgradient_multiplier_vector lam0‖ + 2 * α) ^ (2 : ℕ) +
            1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.fullAveragePenalizedGapLeLogOverSqrt
  | exact _root_.fullAveragePenalizedGapLeLogOverSqrt (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (hAlpha := hAlpha) (k := k) (hk := hk)
  | solve | apply _root_.fullAveragePenalizedGapLeLogOverSqrt <;> assumption

#print axioms recovered_8

theorem recovered_9
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let α := (f xBar - fOpt) / strict_feasibility_margin g xBar
    let rhs :=
      (L / 2) *
        ((‖dual_projected_subgradient_multiplier_vector lam0‖ + 2 * α) ^ (2 : ℕ) +
            1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1)
    max
        (f (fullAvg k) - fOpt)
        (α * positive_constraint_violation gVec (fullAvg k)) ≤
      rhs := by
  first
  | exact _root_.dual_projected_subgradient_full_average_rate_max_le_log_over_sqrt
  | exact _root_.dual_projected_subgradient_full_average_rate_max_le_log_over_sqrt (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (k := k) (hk := hk)
  | solve | apply _root_.dual_projected_subgradient_full_average_rate_max_le_log_over_sqrt <;> assumption

#print axioms recovered_9

theorem recovered_10
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    f (fullAvg k) - fOpt ≤
      (L / 2) *
        ((‖dual_projected_subgradient_multiplier_vector lam0‖ +
              2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar)) ^ (2 : ℕ) +
            1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.dual_projected_subgradient_full_average_objective_gap_le_log_over_sqrt
  | exact _root_.dual_projected_subgradient_full_average_objective_gap_le_log_over_sqrt (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (k := k) (hk := hk)
  | solve | apply _root_.dual_projected_subgradient_full_average_objective_gap_le_log_over_sqrt <;> assumption

#print axioms recovered_10

theorem recovered_11
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible :
      dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hAlpha : 0 < (f xBar - fOpt) / strict_feasibility_margin g xBar)
    {k : ℕ} (hk : 1 ≤ k) :
    positive_constraint_violation gVec (fullAvg k) ≤
      ((L / (2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar))) *
          ((‖dual_projected_subgradient_multiplier_vector lam0‖ +
                2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar)) ^ (2 : ℕ) +
              1 + Real.log ((k : ℝ) + 1))) /
        Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.dual_projected_subgradient_full_average_constraint_norm_le_log_over_sqrt
  | exact _root_.dual_projected_subgradient_full_average_constraint_norm_le_log_over_sqrt (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (hAlpha := hAlpha) (k := k) (hk := hk)
  | solve | apply _root_.dual_projected_subgradient_full_average_constraint_norm_le_log_over_sqrt <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_769966c947a87c8d91be535f
