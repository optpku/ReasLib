import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_47
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_63552287d0113a398009dbd5









                                                                               

noncomputable section

universe u

section

variable {E : Type u} {m : ℕ} [NeZero m]
variable {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt qOpt L γ₀ : ℝ}
variable (lam0 : Fin m → NNReal)

local notation "Λ" => EuclideanSpace ℝ (Fin m)

                                                                                                
                                                     

def recovered_0
    (f : E → ℝ) (fOpt qOpt : ℝ) (g : Fin m → E → ℝ) (xBar : E)
    (L γ₀ : ℝ) (lam0 : Fin m → NNReal) : ℝ :=
  max
    (‖dual_projected_subgradient_multiplier_vector lam0‖ +
      2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar))
    ((f xBar - qOpt) / strict_feasibility_margin g xBar +
      γ₀ * L / (2 * strict_feasibility_margin g xBar) +
      2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar) + γ₀)

                                                                                               
                                                              
                                          
                                                                                               
                                            
@[simp]

example : @recovered_0 = @_root_.dual_projected_subgradient_multiplier_norm_bound := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → ℝ) (fOpt qOpt : ℝ) (g : Fin m → E → ℝ) (xBar : E)
    (L γ₀ : ℝ) (lam0 : Fin m → NNReal) :
    dual_projected_subgradient_multiplier_norm_bound f fOpt qOpt g xBar L γ₀ lam0 =
      max
        (‖dual_projected_subgradient_multiplier_vector lam0‖ +
          2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar))
        ((f xBar - qOpt) / strict_feasibility_margin g xBar +
          γ₀ * L / (2 * strict_feasibility_margin g xBar) +
          2 * ((f xBar - fOpt) / strict_feasibility_margin g xBar) + γ₀) := by
  first
  | exact _root_.dual_projected_subgradient_multiplier_norm_bound_def
  | exact _root_.dual_projected_subgradient_multiplier_norm_bound_def (f := f) (fOpt := fOpt) (qOpt := qOpt) (g := g) (xBar := xBar) (L := L) (γ₀ := γ₀) (lam0 := lam0)
  | solve | apply _root_.dual_projected_subgradient_multiplier_norm_bound_def <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} [NeZero m]
variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
variable {fOpt qOpt L γ₀ : ℝ}
variable (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "q" => lagrangian_dual_objective X f (dual_constraint_vector g)
local notation "lamSeq" => dual_projected_subgradient_method X g xSel γ lam0
local notation "lamVecSeq" =>
  fun n ↦ dual_projected_subgradient_multiplier_vector (lamSeq n)

local notation "xSeq" =>
  dual_projected_subgradient_primal_iterate X g xSel γ lam0

local notation "constraintSeq" =>
  fun n ↦ dual_projected_subgradient_constraint_vector g (xSeq n : E)

                                                                                                
                                                                                           
                                                                                           
                                                           
                                                                  
                                                                                             
                                                                                                 
                                                                       

                    
                                                                             
                                                                                 
                                       
                                                                                           
                                                                           
                                                                                         
                                                                                               
                                                                                                  
                   
                                                                                           
                                                               

lemma recovered_2
    {lam : Λ} (hLam : lam ∈ dual_problem_feasible_set m) :
    dual_projected_subgradient_multiplier_vector
        (fun i ↦ ⟨lam i, (mem_dual_problem_feasible_set.mp hLam) i⟩) =
      lam := by
  first
  | exact _root_.multiplierVector_eq_of_mem_dualProblemFeasibleSet
  | exact _root_.multiplierVector_eq_of_mem_dualProblemFeasibleSet (lam := lam) (hLam := hLam)
  | solve | apply _root_.multiplierVector_eq_of_mem_dualProblemFeasibleSet <;> assumption

#print axioms recovered_2

lemma recovered_3
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    q (lamVecSeq k) =
      ((f (xSeq k : E) + ∑ i, (lamSeq k i : ℝ) * g i (xSeq k : E)) : EReal) := by
  first
  | exact _root_.dualObjective_eq_lagrangianAtPrimalIterate
  | exact _root_.dualObjective_eq_lagrangianAtPrimalIterate (h_admissible := h_admissible) (k := k)
  | solve | apply _root_.dualObjective_eq_lagrangianAtPrimalIterate <;> assumption

#print axioms recovered_3

lemma recovered_4
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    ‖lamVecSeq (k + 1)‖ ≤ ‖lamVecSeq k‖ + γ k := by
  first
  | exact _root_.nextMultiplierNormLeCurrentNormAddStepsize
  | exact _root_.nextMultiplierNormLeCurrentNormAddStepsize (h_admissible := h_admissible) (k := k)
  | solve | apply _root_.nextMultiplierNormLeCurrentNormAddStepsize <;> assumption

#print axioms recovered_4

lemma recovered_5
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) (qOpt : EReal))
    (k : ℕ) (hconstraint : constraintSeq k = 0) :
    (qOpt : EReal) ≤ q (lamVecSeq k) := by
  first
  | exact _root_.dualOptimalValueLeCurrentDualObjectiveOfConstraintEqZero
  | exact _root_.dualOptimalValueLeCurrentDualObjectiveOfConstraintEqZero (h_problem := h_problem) (h_admissible := h_admissible) (hdual_value := hdual_value) (k := k) (hconstraint := hconstraint)
  | solve | apply _root_.dualOptimalValueLeCurrentDualObjectiveOfConstraintEqZero <;> assumption

#print axioms recovered_5

lemma recovered_6
    {lamBar : Fin m → NNReal}
    (hqBar : q (dual_projected_subgradient_multiplier_vector lamBar) = (qOpt : EReal))
    (k : ℕ) :
    qOpt - (f (xSeq k : E) + ∑ i, (lamSeq k i : ℝ) * g i (xSeq k : E)) ≤
      ∑ i, g i (xSeq k : E) * ((lamBar i : ℝ) - (lamSeq k i : ℝ)) := by
  first
  | exact _root_.dualOptimalGapLeConstraintPairingAtIterate
  | exact _root_.dualOptimalGapLeConstraintPairingAtIterate (lamBar := lamBar) (hqBar := hqBar) (k := k)
  | solve | apply _root_.dualOptimalGapLeConstraintPairingAtIterate <;> assumption

#print axioms recovered_6

lemma recovered_7
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {lamBar : Fin m → NNReal}
    (hqBar : q (dual_projected_subgradient_multiplier_vector lamBar) = (qOpt : EReal))
    (k : ℕ)
    (hlow : q (lamVecSeq k) < ((qOpt - γ k * L / 2 : ℝ) : EReal))
    (hconstraint : constraintSeq k ≠ 0) :
    ‖lamVecSeq (k + 1) - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) ≤
      ‖lamVecSeq k - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) := by
  first
  | exact _root_.nextDistanceSqToDualOptimalMultiplierLeOfLowDualValue
  | exact _root_.nextDistanceSqToDualOptimalMultiplierLeOfLowDualValue (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (lamBar := lamBar) (hqBar := hqBar) (k := k) (hlow := hlow) (hconstraint := hconstraint)
  | solve | apply _root_.nextDistanceSqToDualOptimalMultiplierLeOfLowDualValue <;> assumption

#print axioms recovered_7

lemma recovered_8
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    (h_stepsize_le : ∀ k : ℕ, γ k ≤ γ₀)
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) (qOpt : EReal))
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    {lamBar : Fin m → NNReal}
    (hqBar : q (dual_projected_subgradient_multiplier_vector lamBar) = (qOpt : EReal)) :
    ∀ n,
      ‖lamVecSeq n - dual_projected_subgradient_multiplier_vector lamBar‖ ≤
        max
          ‖lamVecSeq 0 - dual_projected_subgradient_multiplier_vector lamBar‖
          ((f xBar - qOpt) / strict_feasibility_margin g xBar +
            γ₀ * L / (2 * strict_feasibility_margin g xBar) +
            ‖dual_projected_subgradient_multiplier_vector lamBar‖ + γ₀) := by
  first
  | exact _root_.distanceToDualOptimalMultiplierLeRadius
  | exact _root_.distanceToDualOptimalMultiplierLeRadius (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (h_stepsize_le := h_stepsize_le) (hdual_value := hdual_value) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (lamBar := lamBar) (hqBar := hqBar)
  | solve | apply _root_.distanceToDualOptimalMultiplierLeRadius <;> assumption

#print axioms recovered_8

theorem recovered_9
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    (h_stepsize_le : ∀ k : ℕ, γ k ≤ γ₀)
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) (qOpt : EReal))
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    (k : ℕ) :
    ‖lamVecSeq k‖ ≤
      dual_projected_subgradient_multiplier_norm_bound f fOpt qOpt g xBar L γ₀ lam0 := by
  first
  | exact _root_.dual_projected_subgradient_multiplier_norm_le_uniform_bound
  | exact _root_.dual_projected_subgradient_multiplier_norm_le_uniform_bound (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (h_stepsize_le := h_stepsize_le) (hdual_value := hdual_value) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (k := k)
  | solve | apply _root_.dual_projected_subgradient_multiplier_norm_le_uniform_bound <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_63552287d0113a398009dbd5
