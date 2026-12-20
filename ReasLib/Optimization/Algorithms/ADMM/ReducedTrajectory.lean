/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Real
public import ReasLib.Optimization.Problems.ADMM.MatrixProblem

/-!
# Reduced ADMM trajectories

A reduced trajectory records the two constraint images and the scaled multiplier.
At each step the new images satisfy two subgradient inclusions, and the multiplier
is incremented by the relaxation factor times their sum. Taking a suffix preserves
these update conditions.

The reduced KKT conditions require the two images to sum to zero and the negative
scaled multiplier to be a common subgradient. `HasConvergenceLimits` records
convergence to such a triple, decay of the residual, and convergence to zero of
both multiplier-tilted extended-real objective differences.
-/

@[expose] public section

namespace ADMM.FiniteMemory

/-- A reduced ADMM trajectory, stated directly through its two proximal
optimality conditions and multiplier update. The initial three vectors are
arbitrary; only generated points have to belong to the objective domains. -/
structure ReducedTrajectory {m : ℕ} (f g : (Fin m → ℝ) → EReal) (γ : ℝ) where
  /-- The first constraint-image sequence. -/
  q : ℕ → Fin m → ℝ
  /-- The second constraint-image sequence. -/
  v : ℕ → Fin m → ℝ
  /-- The scaled multiplier sequence. -/
  u : ℕ → Fin m → ℝ
  /-- Optimality of the first proximal update. -/
  first : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1))
  /-- Optimality of the second proximal update. -/
  second : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1))
  /-- The relaxed multiplier recurrence. -/
  recurrence : ∀ k, u (k + 1) = u k + γ • (q (k + 1) + v (k + 1))

namespace ReducedTrajectory

/-- The suffix starting at iterate `n` of a reduced ADMM trajectory, with the
same objectives and relaxation factor. -/
def drop {m : ℕ} {f g : (Fin m → ℝ) → EReal} {γ : ℝ}
    (z : ReducedTrajectory f g γ) (n : ℕ) : ReducedTrajectory f g γ where
  q := fun k ↦ z.q (n + k)
  v := fun k ↦ z.v (n + k)
  u := fun k ↦ z.u (n + k)
  first := fun k ↦ z.first (n + k)
  second := fun k ↦ z.second (n + k)
  recurrence := fun k ↦ z.recurrence (n + k)

end ReducedTrajectory

/-- KKT conditions for the reduced constraint `q + v = 0`. -/
def ReducedIsKKT {m : ℕ} (f g : (Fin m → ℝ) → EReal)
    (q v u : Fin m → ℝ) : Prop :=
  q + v = 0 ∧ IsSubgradientAt f (-u) q ∧ IsSubgradientAt g (-u) v

/-- The reduced iterates converge jointly to a KKT triple, the constraint residual tends to
zero, and both multiplier-tilted extended-real objective differences tend to zero, including
when the limit points lie on the boundaries of the objective domains. -/
def ReducedTrajectory.HasConvergenceLimits {m : ℕ} {f g : (Fin m → ℝ) → EReal} {γ : ℝ}
    (z : ReducedTrajectory f g γ) : Prop :=
  ∃ qBar vBar uBar, ReducedIsKKT f g qBar vBar uBar ∧
    Filter.Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) Filter.atTop (nhds (qBar, vBar, uBar)) ∧
    Filter.Tendsto (fun k ↦ z.q k + z.v k) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ f (z.q k) - f qBar +
      ((dotProduct uBar (z.q k - qBar) : ℝ) : EReal)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ g (z.v k) - g vBar +
      ((dotProduct uBar (z.v k - vBar) : ℝ) : EReal)) Filter.atTop (nhds 0)

end ADMM.FiniteMemory
