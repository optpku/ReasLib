module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Optimization.Proximal.WithTopIndicator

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
