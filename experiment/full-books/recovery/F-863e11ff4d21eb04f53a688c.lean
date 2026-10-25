import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_19.TrajectoryCore
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_17
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_18
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_6
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_19.ExactTrajectory
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_863e11ff4d21eb04f53a688c







                                                          

noncomputable section

open Matrix
open scoped BigOperators

section

variable {n l : ℕ}

local notation "E" => Fin n → ℝ

variable {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
variable {x : ℕ → polytope_quadratic_feasible_set a} {i : ℕ → Fin l}

local notation "d[" k "]" =>
  polytope_quadratic_conditional_gradient_direction a (x k) (i k)
local notation "λ[" k "]" =>
  polytope_quadratic_exact_line_search_ratio Q b (x k) (d[k])
local notation "κ[" k "]" =>
  dotProduct (d[k]) (Q *ᵥ d[k])

section

variable
  {v0 : stdSimplex ℝ (Fin l)} {xStar : Fin n → ℝ}

local notation "Ω" => convexHull ℝ (Set.range a)
local notation "f_q" => polytope_quadratic_objective Q b
local notation "f_opt" => EReal.toReal (polytope_quadratic_optimal_value Q b a)
local notation "gap[" k "]" => f_q (x k : E) - f_opt

namespace Lemma_13_19_TrajectoryCore

                                                                                               
                                                     

theorem recovered_0
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    min (λ[k]) 1 ∈
      conditional_gradient_exact_line_search_stepsizes
        (polytope_quadratic_objective Q b).toEReal
        (x k) (a (i k)) := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.QuadraticTrajectory.mem_exact_line_search
  | exact _root_.Lemma_13_19_TrajectoryCore.QuadraticTrajectory.mem_exact_line_search (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.QuadraticTrajectory.mem_exact_line_search <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.QuadraticTrajectory.mem_exact_line_search <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_0
alias «is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory_exact_line_search» := Lemma_13_19_TrajectoryCore.recovered_0

theorem recovered_1
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    polytope_quadratic_objective Q b (x (k + 1)) ≤
      polytope_quadratic_objective Q b (x k) := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_nonincreasing
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_nonincreasing (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_nonincreasing <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_nonincreasing <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_1
alias «polytope_quadratic_exact_line_search_objective_nonincreasing» := Lemma_13_19_TrajectoryCore.recovered_1

theorem recovered_2
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i) :
    Antitone (fun k : ℕ ↦ f_q (x k : E)) := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_antitone
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_antitone (htraj := htraj)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_antitone <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_antitone <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_2
alias «polytope_quadratic_exact_line_search_objective_antitone» := Lemma_13_19_TrajectoryCore.recovered_2

theorem recovered_3
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    polytope_quadratic_objective Q b (x k) ≤
      polytope_quadratic_objective Q b (x 0) := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_le_initial
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_le_initial (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_le_initial <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_le_initial <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_3
alias «polytope_quadratic_exact_line_search_objective_le_initial» := Lemma_13_19_TrajectoryCore.recovered_3

theorem recovered_4
    (hinit :
      IsStrictVertexSublevelInitialPoint
        (polytope_quadratic_objective Q b) a (x 0 : E) v0)
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    min (λ[k]) 1 < 1 := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_clipped_stepsize_lt_one
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_clipped_stepsize_lt_one (hinit := hinit) (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_clipped_stepsize_lt_one <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_clipped_stepsize_lt_one <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_4
alias «polytope_quadratic_exact_line_search_clipped_stepsize_lt_one» := Lemma_13_19_TrajectoryCore.recovered_4

theorem recovered_5
    (hinit :
      IsStrictVertexSublevelInitialPoint
        (polytope_quadratic_objective Q b) a (x 0 : E) v0)
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    min (λ[k]) 1 = λ[k] := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_stepsize_eq_ratio
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_stepsize_eq_ratio (hinit := hinit) (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_stepsize_eq_ratio <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_stepsize_eq_ratio <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_5
alias «polytope_quadratic_exact_line_search_stepsize_eq_ratio» := Lemma_13_19_TrajectoryCore.recovered_5

theorem recovered_6
    (hinit :
      IsStrictVertexSublevelInitialPoint
        (polytope_quadratic_objective Q b) a (x 0 : E) v0)
    (htraj : is_polytope_quadratic_conditional_gradient_exact_line_search_trajectory Q b a x i)
    (k : ℕ) :
    polytope_quadratic_objective Q b (x (k + 1)) =
      polytope_quadratic_objective Q b (x k) -
        (1 / 2 : ℝ) * κ[k] * (λ[k]) ^ (2 : ℕ) := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_step_eq
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_step_eq (hinit := hinit) (htraj := htraj) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_step_eq <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_exact_line_search_objective_step_eq <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_6
alias «polytope_quadratic_exact_line_search_objective_step_eq» := Lemma_13_19_TrajectoryCore.recovered_6

theorem recovered_7
    {y : Fin n → ℝ}
    (hy :
      y ∈ constrained_problem_solutions (polytope_quadratic_problem Q b a) Ω) :
    polytope_quadratic_optimal_value Q b a = f_q y := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_optimal_value_eq_of_mem_constrained_problem_solutions
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_optimal_value_eq_of_mem_constrained_problem_solutions (y := y) (hy := hy)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_optimal_value_eq_of_mem_constrained_problem_solutions <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_optimal_value_eq_of_mem_constrained_problem_solutions <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_7
alias «polytope_quadratic_optimal_value_eq_of_mem_constrained_problem_solutions» := Lemma_13_19_TrajectoryCore.recovered_7

theorem recovered_8
    (hboundary :
      IsBoundaryNonExtremeOptimalSolution
        (polytope_quadratic_problem Q b a)
        Ω xStar)
    (k : ℕ) :
    0 ≤ gap[k] := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_gap_nonneg
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_gap_nonneg (hboundary := hboundary) (k := k)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_gap_nonneg <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_gap_nonneg <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_8
alias «polytope_quadratic_objective_gap_nonneg» := Lemma_13_19_TrajectoryCore.recovered_8

theorem recovered_9
    {y z : Fin n → ℝ} (hyz : y ≠ z) :
    f_q (midpoint ℝ y z) < (f_q y + f_q z) / 2 := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_midpoint_lt_avg
  | exact _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_midpoint_lt_avg (y := y) (z := z) (hyz := hyz)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_midpoint_lt_avg <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.polytope_quadratic_objective_midpoint_lt_avg <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_9
alias «polytope_quadratic_objective_midpoint_lt_avg» := Lemma_13_19_TrajectoryCore.recovered_9

theorem recovered_10
    (hboundary :
      IsBoundaryNonExtremeOptimalSolution
        (polytope_quadratic_problem Q b a)
        Ω xStar)
    {y : Fin n → ℝ}
    (hy :
      y ∈ constrained_problem_solutions (polytope_quadratic_problem Q b a) Ω) :
    y = xStar := by
  first
  | exact _root_.Lemma_13_19_TrajectoryCore.QuadraticObjective.eq_boundary_optimizer
  | exact _root_.Lemma_13_19_TrajectoryCore.QuadraticObjective.eq_boundary_optimizer (hboundary := hboundary) (y := y) (hy := hy)
  | solve | apply _root_.Lemma_13_19_TrajectoryCore.QuadraticObjective.eq_boundary_optimizer <;> assumption
  | solve | symm; apply _root_.Lemma_13_19_TrajectoryCore.QuadraticObjective.eq_boundary_optimizer <;> assumption

#print axioms Lemma_13_19_TrajectoryCore.recovered_10
alias «polytope_quadratic_eq_boundary_optimizer_of_mem_constrained_problem_solutions» := Lemma_13_19_TrajectoryCore.recovered_10
end Lemma_13_19_TrajectoryCore

end

end


end


end Recovery_F_863e11ff4d21eb04f53a688c
