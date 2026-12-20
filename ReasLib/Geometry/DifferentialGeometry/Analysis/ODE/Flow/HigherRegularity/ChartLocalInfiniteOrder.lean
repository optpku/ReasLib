/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.InfiniteOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FiniteOrder
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Metric Function Real
open scoped ContDiff NNReal Uniformity

section LocalFlowTubeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem exists_fderiv_bound_on_flow_tube_local
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hf_one : ContDiffOn ℝ 1 (uncurry f) Ω)
    (hΩ_flow :
      ∀ x ∈ closedBall x₀ (r : ℝ), ∀ τ ∈ Icc tmin tmax,
        (τ, Φ (x, τ)) ∈ Ω)
    {T ρ : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hρ_le : ρ ≤ (r : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closedBall x₀ ρ, ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
        ‖fderiv ℝ (f τ) (Φ (x, τ))‖ ≤ M := by
  let := FiniteDimensional.proper ℝ E
  have hr := closedBall_subset_closedBall (x := x₀) hρ_le
  exact hΦ.exists_bound_spatialCoeff (isCompact_closedBall x₀ ρ) isCompact_Icc hr hsub
    hΩ hf_one (fun p hp => hΩ_flow p.1 (hr hp.1) p.2 (hsub hp.2))

end LocalFlowTubeBounds

end DifferentialGeometry.Analysis.ODE.Flow

end
