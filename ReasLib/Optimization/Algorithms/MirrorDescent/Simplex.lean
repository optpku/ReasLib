/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.StdSimplex
public import ReasLib.Analysis.Convex.StandardSimplex
public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Optimization.Algorithms.MirrorDescent.RealIteration
public import ReasLib.Optimization.Algorithms.Subgradient.Projected
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Optimization.BestValue
public import ReasLib.Optimization.Problems.ConstrainedProblem
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Optimization.Bregman.Quadratic
import ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean
import ReasLib.Optimization.Algorithms.MirrorDescent.StepBounds
import Mathlib.Tactic.NormNum

/-!
# Euclidean mirror descent on the simplex

The half-squared Euclidean norm is a Bregman potential of modulus one on the
standard simplex. Its Bregman distance from the uniform point to any
feasible comparator is at most one.

Projected subgradient iterates started at the uniform point satisfy the
mirror-descent trajectory conditions for this potential. With a bounded
subgradient norm and the prescribed constant stepsize, the best objective
gap through iteration `N` is at most `√2 L_f / √(N + 1)`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

public section

open WithLp (toLp)

variable {n : ℕ}

/-- The extended-real half-squared norm has Bregman potential modulus `1` on the
Euclidean standard simplex. -/
instance half_squared_norm_isBregmanPotentialOn_simplex :
    IsBregmanPotentialOn
      (Function.toEReal (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 : ℕ) / 2))
      (toLp 2 '' standardSimplex ℝ (Fin n)) 1 :=
  halfSquaredNorm_isBregmanPotentialOn _ (EuclideanSpace.stdSimplex_convex (Fin n))

/-- For positive dimension, the half-squared-norm Bregman distance from a Euclidean
standard simplex point to the uniform point is at most `1`. -/
theorem half_squared_norm_bregman_le_one_of_mem_simplex
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ toLp 2 '' standardSimplex ℝ (Fin n)) :
    bregmanDistance (Function.toEReal (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 : ℕ) / 2))
      x (uniform_simplex_point hn) ≤ 1 := by
  -- The quadratic formula reduces the bound to the squared diameter of the simplex.
  rw [bregmanDistance_halfSquaredNorm_eq_half_norm_sub_sq, div_le_iff₀ (by norm_num)]
  simpa using
    EuclideanSpace.norm_sq_sub_le_two_of_mem_stdSimplex hx (uniform_simplex_point hn).property

variable {f : EuclideanSpace ℝ (Fin n) → EReal}
variable {XStar : Set (EuclideanSpace ℝ (Fin n))} {fOpt : ℝ}

/-- For mirror descent on the Euclidean standard simplex with the half-squared norm
and uniform initialization, suppose `h_bound.L_f` bounds the subgradient norms and
the first `N + 1` steps are `√2 / (L_f √(N + 1))`. The running-best objective gap
through iteration `N` is at most `√2 L_f / √(N + 1)`. -/
theorem euclidean_simplex_mirror_descent_best_value_gap_le
    (h_bound : SubgradientNormBoundOn f (toLp 2 '' standardSimplex ℝ (Fin n)))
    (hn : 0 < n)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_problem : IsConstrainedConvexProblem f (toLp 2 '' standardSimplex ℝ (Fin n)) XStar fOpt)
    (h_traj : ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
      (fun y ↦ (f y).toReal)
      (fun z ↦ ‖z‖ ^ (2 : ℕ) / 2) (toLp 2 '' standardSimplex ℝ (Fin n)) x g t)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ XStar)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    {N : ℕ}
    (h_stepsize :
      ∀ k : Fin (N + 1),
        t k = Real.sqrt 2 / (h_bound.L_f * Real.sqrt (N + 1 : ℝ))) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      Real.sqrt 2 * h_bound.L_f / Real.sqrt (N + 1 : ℝ) := by
  let ω := Function.toEReal (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 : ℕ) / 2)
  have hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z := by
    intro z _
    simpa [ω, Function.toEReal] using
      (hasGradientAt_half_squared_norm_div_two z).differentiableAt
  have h_bregman_upper : bregmanDistance ω xStar (x 0) ≤ 1 := by
    rw [hx0]
    apply half_squared_norm_bregman_le_one_of_mem_simplex hn
    exact (mem_constrained_problem_solutions_iff.mp (h_problem.optimal_set_eq ▸ hxStar)).1
  have h_stepsize' :
      (fun k : Fin (N + 1) ↦ t k) =
        mirror_descent_textbook_stepsize 1 h_bound.L_f 1 N := by
    funext k
    simpa using h_stepsize k
  -- The quadratic modulus and the initial Bregman bound are both one.
  have h_rate :=
    mirror_descent_best_value_gap_le_one_div_sqrt_of_constant_stepsizes
      h_problem (half_squared_norm_isBregmanPotentialOn_simplex (n := n)) hω_diff h_bound
      h_traj 1 hxStar h_bregman_upper h_stepsize'
  simpa [mul_comm] using h_rate

/-- Projected-subgradient iterates on the Euclidean standard simplex started at its
uniform point form a mirror-descent trajectory for the half-squared norm when the
selected directions are Euclidean subgradients and all stepsizes are positive. -/
theorem projected_subgradient_method_is_mirror_descent_trajectory
    (g : ℕ → (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n))
    (t : ℕ → ℝ) (hn : 0 < n)
    (h_problem : IsConstrainedConvexProblem f (toLp 2 '' standardSimplex ℝ (Fin n)) XStar fOpt)
    (h_subgrad :
      let C := (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
      ∀ k,
        g k (projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t (uniform_simplex_point hn) k) ∈
          euclideanSubdifferentialAt (fun y ↦ (f y).toReal)
            (projected_subgradient_method_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex g t (uniform_simplex_point hn) k))
    (h_stepsize_pos : ∀ k, 0 < t k) :
    let C := (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
    ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
      (fun y ↦ (f y).toReal)
      (fun z ↦ ‖z‖ ^ (2 : ℕ) / 2) C
      (projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t (uniform_simplex_point hn))
      (fun k ↦ g k (projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t (uniform_simplex_point hn) k))
      t := by
  exact ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean.projectedSubgradient_isMirrorDescentTrajectory
    (fun y ↦ (f y).toReal) _ h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t (uniform_simplex_point hn) (fun k ↦ ⟨h_subgrad k, h_stepsize_pos k⟩)
