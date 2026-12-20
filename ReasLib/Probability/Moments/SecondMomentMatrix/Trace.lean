/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import ReasLib.Probability.Moments.SecondMomentMatrix.Basic

/-!
# Trace of the second-moment matrix

For a square-integrable real Euclidean random vector, the trace of its uncentered
second-moment matrix is the integral of its squared norm. Under a probability
measure, this integral is the expected squared norm.
-/

public section

noncomputable section

namespace ProbabilityTheory

universe u v

/-- For a square-integrable real Euclidean random vector `X` under a finite measure `μ`,
the integral of its squared norm equals the trace of its uncentered second-moment matrix. -/
theorem integral_norm_sq_eq_trace_secondMomentMatrix
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MeasureTheory.MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (secondMomentMatrix μ X) := by
  classical
  -- Extract the scalar `L²` control for each coordinate of the random vector.
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  -- Each coordinate square is integrable, so the finite sum may pass through the integral.
  have hCoordSq : ∀ i, MeasureTheory.Integrable (fun ω ↦ (X ω i) ^ 2) μ := by
    intro i
    simpa [Real.norm_eq_abs, sq_abs] using (hXcoord i).integrable_norm_pow' (p := 2)
  -- Normalize both sides to the same sum of coordinatewise second moments.
  calc
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ ω, ∑ i, (X ω i) ^ 2 ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ i, ∫ ω, (X ω i) ^ 2 ∂μ := by
      simpa using
        (MeasureTheory.integral_finsetSum (s := Finset.univ)
          (f := fun i ω ↦ (X ω i) ^ 2) fun i _ ↦ hCoordSq i)
    _ = Matrix.trace (secondMomentMatrix μ X) := by
      symm
      simp [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply, pow_two]

/-- For a square-integrable real Euclidean random vector `X` under a probability measure `μ`,
the expected squared norm equals the trace of its uncentered second-moment matrix. -/
theorem expected_sqNorm_eq_trace_secondMomentMatrix
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MeasureTheory.MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (secondMomentMatrix μ X) :=
  integral_norm_sq_eq_trace_secondMomentMatrix hX

end ProbabilityTheory
