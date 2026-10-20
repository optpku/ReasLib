import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_12
import ReasLib.Analysis.Optimization.FeasibleSet
import ReasLib.Analysis.Optimization.PartialAveraging
import ReasLib.Analysis.Real.Sqrt
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_62a2dd938e7006de5eef3e2a



                                                                               

universe u v

open scoped BigOperators

section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]
variable {m : ℕ}
variable (x : ℕ → E) (γ : ℕ → ℝ) (h : ℕ → G)

                                                                                                
                                                                                           
                                                                                               
                                                  

local notation "x̄[" k "]" =>
  Finset.sum (Finset.Icc (k / 2) k) fun n ↦
    ((γ n / ‖h n‖) /
      Finset.sum (Finset.Icc (k / 2) k) (fun j ↦ γ j / ‖h j‖)) • x n

                                                                                               

def recovered_0 {m : ℕ} (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  {y | y ∈ X ∧ ∀ i : Fin m, g i y ≤ 0}

                                                                                                  
                                     
                                                                                           
                      

example : @recovered_0 = (by first | exact @_root_.dual_projected_subgradient_feasible_set | (apply _root_.dual_projected_subgradient_feasible_set <;> assumption) | (intros; apply _root_.dual_projected_subgradient_feasible_set <;> assumption)) := rfl
#print axioms recovered_0
abbrev partialAveragingFeasibleSet {m : ℕ} (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  {y | y ∈ X ∧ ∀ i : Fin m, g i y ≤ 0}

                                                                                                  
                                     
                                                                                           
                      

theorem recovered_1
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε := by
  first
  | exact _root_.rate_bound_of_iteration_count_lb
  | exact _root_.rate_bound_of_iteration_count_lb (M := M) (ε := ε) (k := k) (hM := hM) (hε := hε) (hk := hk)
  | solve | apply _root_.rate_bound_of_iteration_count_lb <;> assumption
  | solve | symm; apply _root_.rate_bound_of_iteration_count_lb <;> assumption

#print axioms recovered_1
alias «rate_bound_le_epsilon_of_iteration_count» := recovered_1

theorem recovered_2
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    (fOpt M ε : ℝ) (k : ℕ)
    (hM : 0 ≤ M) (hε : 0 < ε)
    (h_rate : f x̄[k] - fOpt ≤ M / Real.sqrt ((k : ℝ) + 1))
    (h_feasible : x̄[k] ∈ partialAveragingFeasibleSet X g)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    x̄[k] ∈
      partialAveragingFeasibleSet X g ∩
        (fun y ↦ (f y : EReal)) ⁻¹' Set.Iic (fOpt + ε : EReal) := by
  constructor
  ·                                                                                
    exact h_feasible
  ·                                                                                   
    have h_rate_to_epsilon : M / Real.sqrt ((k : ℝ) + 1) ≤ ε :=
      rate_bound_le_epsilon_of_iteration_count M ε k hM hε hk
    have h_gap : f x̄[k] - fOpt ≤ ε := le_trans h_rate h_rate_to_epsilon
    have h_sublevel : f x̄[k] ≤ fOpt + ε := by
      linarith
    change ((f x̄[k] : EReal) ≤ (fOpt + ε : EReal))
    exact_mod_cast h_sublevel
#print axioms recovered_2
alias «partial_averaging_iterate_mem_feasible_sublevel_set_of_iteration_count» := recovered_2
end



end Recovery_F_62a2dd938e7006de5eef3e2a
