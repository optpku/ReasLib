import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_62a2dd938e7006de5eef3e2a



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open scoped BigOperators

section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]
variable {m : ℕ}
variable (x : ℕ → E) (γ : ℕ → ℝ) (h : ℕ → G)

/- Proposition 8.12 is `source-facing`: the textbook claims the `O(ε⁻²)` iteration complexity of
the partial averaging scheme. In this standalone item file, the clean public surface is the
explicit partial-average iterate together with the textbook feasible set and objective sublevel
condition, avoiding any new asymptotic wrapper. -/

local notation "x̄[" k "]" =>
  Finset.sum (Finset.Icc (k / 2) k) fun n ↦
    ((γ n / ‖h n‖) /
      Finset.sum (Finset.Icc (k / 2) k) (fun j ↦ γ j / ‖h j‖)) • x n

/-  The feasible set determined by the ambient constraint set `X` and inequality family `g`. -/

def recovered_0 {m : ℕ} (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  {y | y ∈ X ∧ ∀ i : Fin m, g i y ≤ 0}

-- Proof sketch: square the inequality `M / √(k + 1) ≤ ε` and rearrange it exactly as in the usual
-- `O(ε⁻²)` iteration-count estimate.
/-  The standard iteration threshold `M² / ε² - 1 ≤ k` implies the corresponding rate bound
`M / √(k + 1) ≤ ε`. -/

example : @recovered_0 = @_root_.partialAveragingFeasibleSet := rfl
#print axioms recovered_0

theorem recovered_1
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε := by
  first
  | exact _root_.rate_bound_le_epsilon_of_iteration_count
  | solve | apply _root_.rate_bound_le_epsilon_of_iteration_count <;> assumption

#print axioms recovered_1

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
  first
  | exact _root_.partial_averaging_iterate_mem_feasible_sublevel_set_of_iteration_count
  | solve | apply _root_.partial_averaging_iterate_mem_feasible_sublevel_set_of_iteration_count <;> assumption

#print axioms recovered_2
end



end Recovery_F_62a2dd938e7006de5eef3e2a
