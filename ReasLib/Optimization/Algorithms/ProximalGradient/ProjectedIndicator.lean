/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Optimization.Proximal.WithTopIndicator

/-!
# Projected gradient as an indicator proximal step

For a nonempty closed nonconvex set in Euclidean space, the proximal
map of its indicator at the gradient-shifted point is the set of nearest
feasible points. Applying this identity at every positive inverse
stepsize gives an equivalence between forward–backward trajectories
with the indicator penalty and projected-gradient trajectories.
-/

public section

/-- For the indicator of a nonempty closed nonconvex set in Euclidean space, proximal
forward-backward iterates are exactly the projected gradient iterates for a continuously
differentiable smooth term and positive inverse stepsizes. -/
theorem Moreau.proximalGradient_indicatorTop_iff {dim : ℕ}
    (feasible : Set (EuclideanSpace ℝ (Fin dim)))
    (smooth : EuclideanSpace ℝ (Fin dim) → ℝ) (step : ℕ → ℝ)
    (iterates : ℕ → EuclideanSpace ℝ (Fin dim))
    (hNonempty : feasible.Nonempty) (hClosed : IsClosed feasible)
    (hNonconvex : ¬ Convex ℝ feasible) (hSmooth : ContDiff ℝ 1 smooth)
    (hStep : ∀ idx : ℕ, 0 < step idx) :
    (∀ idx : ℕ, iterates (idx + 1) ∈
      Moreau.prox feasible.indicatorTop (step idx)
        (iterates idx - (step idx)⁻¹ • gradient smooth (iterates idx))) ↔
    (∀ idx : ℕ, iterates (idx + 1) ∈ feasible.metricProjection
      (iterates idx - (step idx)⁻¹ • gradient smooth (iterates idx))) := by
  -- At each index the two updates use the same gradient-shifted center.
  refine forall_congr' fun idx ↦ ?_
  rw [Moreau.prox_indicatorTop_eq_metricProjection feasible
    (iterates idx - (step idx)⁻¹ • gradient smooth (iterates idx))
    (step idx) hNonempty hClosed (hStep idx)]
