/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.Real
public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Optimization.Algorithms.ADMM.Trajectory

/-!
# Uniform convergence of exact two-block ADMM

Rank-free convergence means vanishing primal residuals and second-block
increments, convergence to the optimal objective value, and convergence
to an optimal multiplier. Full convergence asks for a joint primal-dual KKT
limit. Uniform convergence at a given relaxation factor requires the rank-free
conclusions for every eligible convex problem and positive penalty, and the
full conclusion when both constraint maps are injective.

The endpoint is the supremum of positive factors below which every positive
relaxation has uniform convergence. A failure at any positive factor bounds
this set of factors from above.
-/

@[expose] public section

namespace ADMM

namespace Trajectory

/-- An exact ADMM trajectory has rank-free convergence when the primal residual and second-block
increment tend to zero, the objective values tend to the optimal value, and the multipliers tend to
an optimal multiplier. -/
def Converges {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m} {β γ : ℝ}
    (z : Trajectory P β γ) : Prop :=
  Filter.Tendsto z.primalResidual Filter.atTop (nhds 0) ∧
    Filter.Tendsto z.secondIncrement Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ P.objective (z.x k) (z.y k)) Filter.atTop (nhds P.optimalValue) ∧
    ∃ multiplier, P.IsOptimalMultiplier multiplier ∧
      Filter.Tendsto z.multiplier Filter.atTop (nhds multiplier)

/-- Rank-free convergence is equivalent to vanishing primal residual and second-block increment,
convergence of the objective values to the optimal value, and convergence of the multipliers to an
optimal multiplier. -/
theorem converges_iff {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m} {β γ : ℝ}
    {z : Trajectory P β γ} :
    z.Converges ↔
      Filter.Tendsto z.primalResidual Filter.atTop (nhds 0) ∧
        Filter.Tendsto z.secondIncrement Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ P.objective (z.x k) (z.y k)) Filter.atTop (nhds P.optimalValue) ∧
        ∃ multiplier, P.IsOptimalMultiplier multiplier ∧
          Filter.Tendsto z.multiplier Filter.atTop (nhds multiplier) := by
  -- Unfolding `Converges` exposes exactly the displayed conjunction.
  rfl

/-- The entire primal-dual trajectory converges to a KKT triple. -/
def ConvergesToKKT {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m} {β γ : ℝ}
    (z : Trajectory P β γ) : Prop :=
  ∃ xBar yBar multiplierBar, P.IsKKT xBar yBar multiplierBar ∧
    Filter.Tendsto (fun k ↦ (z.x k, z.y k, z.multiplier k)) Filter.atTop
      (nhds (xBar, yBar, multiplierBar))

/-- Full trajectory convergence is convergence to some certified KKT triple. -/
theorem convergesToKKT_iff {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m} {β γ : ℝ}
    {z : Trajectory P β γ} :
    z.ConvergesToKKT ↔
      ∃ xBar yBar multiplierBar, P.IsKKT xBar yBar multiplierBar ∧
        Filter.Tendsto (fun k ↦ (z.x k, z.y k, z.multiplier k)) Filter.atTop
          (nhds (xBar, yBar, multiplierBar)) := by
  -- Unfolding `ConvergesToKKT` exposes exactly this certified limit statement.
  rfl

/-- Both constraint images have limits, the trajectory has rank-free convergence,
and the full trajectory tends to a KKT triple when both constraint maps are injective. -/
def HasConvergenceLimits {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m} {β γ : ℝ}
    (z : Trajectory P β γ) : Prop :=
  (∃ qBar, Filter.Tendsto (fun k ↦ P.A.mulVec (z.x k)) Filter.atTop (nhds qBar)) ∧
  (∃ vBar, Filter.Tendsto (fun k ↦ P.B.mulVec (z.y k)) Filter.atTop (nhds vBar)) ∧
  z.Converges ∧
  (Function.Injective P.A.mulVec → Function.Injective P.B.mulVec → z.ConvergesToKKT)

end Trajectory

/-- Uniform convergence at `γ` for every finite-dimensional Euclidean two-block
problem, positive penalty, and exact trajectory satisfying the standard convexity
and KKT assumptions. -/
def UniformConvergenceAt (γ : ℝ) : Prop :=
  ∀ (n₁ n₂ m : ℕ) (P : Problem n₁ n₂ m),
    IsClosedProperConvex P.f → IsClosedProperConvex P.g →
    (∃ x y multiplier, P.IsKKT x y multiplier) →
    ∀ (β : ℝ), 0 < β → ∀ z : Trajectory P β γ,
      z.Converges ∧
        (Function.Injective P.A.mulVec → Function.Injective P.B.mulVec → z.ConvergesToKKT)

/-- Uniform convergence expands to the rank-free conclusions for every exact
trajectory and full convergence whenever both constraint maps are injective. -/
theorem uniformConvergenceAt_iff {γ : ℝ} :
    UniformConvergenceAt γ ↔
      ∀ (n₁ n₂ m : ℕ) (P : Problem n₁ n₂ m),
        IsClosedProperConvex P.f → IsClosedProperConvex P.g →
        (∃ x y multiplier, P.IsKKT x y multiplier) →
        ∀ (β : ℝ), 0 < β → ∀ z : Trajectory P β γ,
          z.Converges ∧
            (Function.Injective P.A.mulVec → Function.Injective P.B.mulVec →
              z.ConvergesToKKT) := by
  -- Unfolding `UniformConvergenceAt` preserves the displayed binders and implications.
  rfl

/-- If uniform ADMM convergence fails at a positive relaxation factor `t`, then `t`
bounds all positive initial prefixes of uniform convergence from above. -/
theorem prefix_bddAbove_of_not_uniformConvergenceAt {t : ℝ} (ht : 0 < t)
    (hfail : ¬ UniformConvergenceAt t) :
    BddAbove {c : ℝ | 0 < c ∧ ∀ s, 0 < s → s < c → UniformConvergenceAt s} := by
  refine ⟨t, ?_⟩
  intro c hc
  exact le_of_not_gt (fun htc ↦ hfail (hc.2 t ht htc))

/-- The endpoint of the initial interval of relaxation factors with uniform convergence. -/
noncomputable def uniformConvergenceEndpoint : ℝ :=
  sSup {c : ℝ | 0 < c ∧ ∀ γ, 0 < γ → γ < c → UniformConvergenceAt γ}

/-- The uniform-convergence endpoint is the supremum of positive valid initial prefixes. -/
theorem uniformConvergenceEndpoint_def :
    uniformConvergenceEndpoint =
      sSup {c : ℝ | 0 < c ∧ ∀ γ, 0 < γ → γ < c → UniformConvergenceAt γ} := by
  -- The endpoint definition reduces directly to this supremum expression.
  rfl

/-- If the set of positive uniform-convergence prefixes is bounded above, then any
positive `c` with uniform convergence at every `t` in `(0, c)` is at most the endpoint. -/
theorem le_uniformConvergenceEndpoint_of_prefix {c : ℝ} (hc : 0 < c)
    (hPrefix : ∀ t, 0 < t → t < c → UniformConvergenceAt t)
    (hBdd : BddAbove {s : ℝ | 0 < s ∧ ∀ t, 0 < t → t < s → UniformConvergenceAt t}) :
    c ≤ uniformConvergenceEndpoint := by
  rw [uniformConvergenceEndpoint_def]
  exact le_csSup hBdd ⟨hc, hPrefix⟩

end ADMM
