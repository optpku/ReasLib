/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Monotone FISTA trajectories

Each monotone FISTA step forms a proximal-gradient trial point at the extrapolated
point. The next accepted iterate has objective value at most the smaller of the
previous accepted value and the trial value. The next extrapolation uses momentum
corrections involving both the trial point and the accepted iterates.

The residual relative to an optimizer and its recurrence provide the algebra used
to estimate the objective gap.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- A monotone FISTA trajectory starts with `y 0 = x 0`. At each step, `z k` is the
proximal-gradient point of `y k` with positive parameter `L k`, and the next accepted iterate
has composite objective at most both the trial point and the current iterate. The next search
point adds two FISTA momentum corrections to the next accepted iterate, using its displacement
to the trial point and its change from the current iterate. The regularizer is proper,
lower semicontinuous, and convex. -/
def is_mfista_trajectory
    (f : E → ℝ) (g : E → EReal)
    [hproper : IsProperExtendedRealFunction g]
    [hlsc : Fact (LowerSemicontinuous g)] [hconv : Fact (is_convex_function g)]
    (x y z : ℕ → E) (L : ℕ → PosReal) : Prop :=
  y 0 = x 0 ∧
    (∀ k : ℕ,
      z k = T[L k; f, g] (y k) ∧
        (f.toEReal + g) (x (k + 1)) ≤
          min ((f.toEReal + g) (z k))
            ((f.toEReal + g) (x k)) ∧
        y (k + 1) =
          x (k + 1) +
            (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
              (z k - x (k + 1)) +
            ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
              (x (k + 1) - x k))

section

variable {f : E → ℝ} {g : E → EReal}
variable [IsProperExtendedRealFunction g]
variable [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
variable {x y z : ℕ → E} {L : ℕ → PosReal}

namespace is_mfista_trajectory

/-- An initial equality and the grouped law at every iteration define an MFISTA trajectory. -/
theorem mk (init : y 0 = x 0)
    (step : ∀ k : ℕ,
        z k = T[L k; f, g] (y k) ∧
          (f.toEReal + g) (x (k + 1)) ≤
            min ((f.toEReal + g) (z k))
              ((f.toEReal + g) (x k)) ∧
          y (k + 1) =
            x (k + 1) +
              (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
                (z k - x (k + 1)) +
              ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
                (x (k + 1) - x k)) :
    is_mfista_trajectory f g x y z L :=
  ⟨init, step⟩

/-- In an MFISTA trajectory the initial search point equals the initial accepted iterate. -/
theorem init (htraj : is_mfista_trajectory f g x y z L) : y 0 = x 0 :=
  (show _ ∧ _ from htraj).1

/-- At each MFISTA iteration, the trial point is a proximal-gradient point, the accepted
iterate satisfies the minimum objective bound, and the search point follows the
two-term momentum extrapolation. -/
theorem step (htraj : is_mfista_trajectory f g x y z L) :
    ∀ k : ℕ,
        z k = T[L k; f, g] (y k) ∧
          (f.toEReal + g) (x (k + 1)) ≤
            min ((f.toEReal + g) (z k))
              ((f.toEReal + g) (x k)) ∧
          y (k + 1) =
            x (k + 1) +
              (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
                (z k - x (k + 1)) +
              ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
                (x (k + 1) - x k) :=
  (show _ ∧ _ from htraj).2

/-- Applying an MFISTA trajectory proof to an index gives the proximal-gradient identity,
objective bound, and extrapolation equation at that index. -/
instance instCoeFun :
    CoeFun
      (is_mfista_trajectory f g x y z L)
      (fun _ ↦
        ∀ k : ℕ,
          z k = T[L k; f, g] (y k) ∧
            (f.toEReal + g) (x (k + 1)) ≤
              min ((f.toEReal + g) (z k))
                ((f.toEReal + g) (x k)) ∧
            y (k + 1) =
              x (k + 1) +
                (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
                  (z k - x (k + 1)) +
                ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
                  (x (k + 1) - x k)) where
  coe htraj := htraj.step

/-- Along an MFISTA trajectory, the initialization clause is `y 0 = x 0`. -/
theorem y_zero
    (htraj : is_mfista_trajectory f g x y z L) :
    y 0 = x 0 := by
  -- The initialization clause is stored directly in the trajectory owner.
  exact htraj.init

/-- Along an MFISTA trajectory, `z k` is the canonical prox-gradient point `T[L k; f, g] (y k)`.
-/
theorem z_eq
    (htraj : is_mfista_trajectory f g x y z L) (k : ℕ) :
    z k = T[L k; f, g] (y k) := by
  -- The first component of the per-step data is the prox-gradient identity.
  exact (htraj k).1

/-- Along an MFISTA trajectory, the next accepted iterate has objective at most the minimum of the
trial point objective and the current iterate objective. -/
theorem x_next_objective_le_min
    (htraj : is_mfista_trajectory f g x y z L) (k : ℕ) :
    (f.toEReal + g) (x (k + 1)) ≤
      min ((f.toEReal + g) (z k))
        ((f.toEReal + g) (x k)) := by
  -- The second component of the per-step data is the monotonicity inequality.
  exact (htraj k).2.1

/-- Along an MFISTA trajectory, `y (k + 1)` adds two momentum corrections to the next
accepted iterate, using the trial-point displacement and the change in accepted iterates. -/
theorem y_succ
    (htraj : is_mfista_trajectory f g x y z L) (k : ℕ) :
    y (k + 1) =
      x (k + 1) +
        (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
          (z k - x (k + 1)) +
        ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
          (x (k + 1) - x k) := by
  -- The final component of the per-step data is the MFISTA extrapolation rule.
  exact (htraj k).2.2

end is_mfista_trajectory

/-- An MFISTA trajectory is equivalent to initialization and the separately quantified proximal-gradient,
objective-bound, and extrapolation laws. -/
theorem is_mfista_trajectory_iff :
    is_mfista_trajectory f g x y z L ↔
      y 0 = x 0 ∧
        (∀ k : ℕ, z k = T[L k; f, g] (y k)) ∧
        (∀ k : ℕ,
          (f.toEReal + g) (x (k + 1)) ≤
            min ((f.toEReal + g) (z k))
              ((f.toEReal + g) (x k))) ∧
        (∀ k : ℕ,
          y (k + 1) =
            x (k + 1) +
              (fista_momentum_sequence k / fista_momentum_sequence (k + 1)) •
                (z k - x (k + 1)) +
              ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
                (x (k + 1) - x k)) := by
  constructor
  · intro htraj
    -- Read the owner through its public companion projections.
    refine ⟨is_mfista_trajectory.y_zero htraj, ?_, ?_, ?_⟩
    · intro k
      -- Each prox-gradient point is recovered from the step projection.
      exact is_mfista_trajectory.z_eq htraj k
    · intro k
      -- The displayed monotonicity clause is recovered from the same step data.
      exact is_mfista_trajectory.x_next_objective_le_min htraj k
    · intro k
      -- The extrapolated search point is the third component of the step data.
      exact is_mfista_trajectory.y_succ htraj k
  · rintro ⟨hy0, hz, hobj, hy⟩
    -- Group the three laws at each index.
    refine is_mfista_trajectory.mk hy0 ?_
    intro k
    exact ⟨hz k, hobj k, hy k⟩

/-- Along an MFISTA trajectory, the next accepted iterate has objective no larger than the
prox-gradient point `z k`. -/
theorem is_mfista_trajectory_x_next_objective_le_prox
    (htraj : is_mfista_trajectory f g x y z L) (k : ℕ) :
    (f.toEReal + g) (x (k + 1)) ≤
      (f.toEReal + g) (z k) := by
  -- Project the `min` bound to its left branch.
  exact le_trans (is_mfista_trajectory.x_next_objective_le_min htraj k) (min_le_left _ _)

/-- Along an MFISTA trajectory, the next accepted iterate has objective no larger than the previous
iterate `x k`. -/
theorem is_mfista_trajectory_x_next_objective_le_current
    (htraj : is_mfista_trajectory f g x y z L) (k : ℕ) :
    (f.toEReal + g) (x (k + 1)) ≤
      (f.toEReal + g) (x k) := by
  -- Project the same `min` bound to the current-iterate branch.
  exact le_trans (is_mfista_trajectory.x_next_objective_le_min htraj k) (min_le_right _ _)

end

namespace IsFastProximalGradientProblem

variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

/-- An MFISTA trajectory for a fast proximal-gradient problem, whose hypotheses supply
properness, lower semicontinuity, and convexity of the regularizer. -/
abbrev IsMfistaTrajectory
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x y z : ℕ → E) (L : ℕ → PosReal) : Prop :=
  is_mfista_trajectory f g
    (hproper := instIsProperExtendedRealFunctionRightOfIsFastProximalGradientProblem hproblem)
    (hlsc := instFactLowerSemicontinuousRightOfIsFastProximalGradientProblem hproblem)
    (hconv := instFactIsConvexFunctionRightOfIsFastProximalGradientProblem hproblem)
    x y z L

end IsFastProximalGradientProblem

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]
variable {x y z : ℕ → E} {L : ℕ → PosReal} {xStar : E}

/-- The MFISTA residual at index `n` is
`tₙ • z n - (xStar + (tₙ - 1) • x n)`, where `tₙ` is the FISTA momentum. -/
def mfistaResidualToOptimal
    (x z : ℕ → E) (xStar : E) (n : ℕ) : E :=
  fista_momentum_sequence n • z n -
    (xStar + (fista_momentum_sequence n - 1) • x n)

/-- The MFISTA extrapolation formula gives an identity between
the pre-step vector and the previous residual. -/
lemma mfistaPrestepVector_eq_previousResidual
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (n : ℕ) :
    fista_momentum_sequence (n + 1) • y (n + 1) -
        (xStar + (fista_momentum_sequence (n + 1) - 1) • x (n + 1)) =
      mfistaResidualToOptimal x z xStar n :=
  by
  have htnNext_pos : 0 < fista_momentum_sequence (n + 1) := by
    exact lt_of_lt_of_le zero_lt_one (mfistaMomentum_one_le (n + 1))
  have hmul_z :
      fista_momentum_sequence (n + 1) *
          (fista_momentum_sequence n / fista_momentum_sequence (n + 1)) =
        fista_momentum_sequence n := by
    field_simp [htnNext_pos.ne']
  have hmul_x :
      fista_momentum_sequence (n + 1) *
          ((fista_momentum_sequence n - 1) / fista_momentum_sequence (n + 1)) =
        fista_momentum_sequence n - 1 := by
    field_simp [htnNext_pos.ne']
  -- Rewrite the MFISTA pre-step vector through the exact `y_succ` formula once,
  -- then collapse the scaled coefficients back to the previous residual.
  rw [@is_mfista_trajectory.y_succ E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj n,
    mfistaResidualToOptimal]
  simp_rw [smul_add, smul_sub, smul_smul]
  rw [hmul_z, hmul_x]
  simp_rw [sub_eq_add_neg]
  module

end
