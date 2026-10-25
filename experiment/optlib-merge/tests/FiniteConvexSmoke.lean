import ReasLib.Analysis.Convex.Continuous
import experiment.«optlib-merge».tests.FiniteConvexRecovery
noncomputable section
open Set Metric Bornology
-- Whole-ball boundedness needs only a seminormed space, even without separation.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {r : ℝ} (hf : ConvexOn ℝ (ball x r) f)
    (hu : BddAbove (f '' ball x r)) : IsBounded (f '' ball x r) :=
  hf.isBounded_image_ball_of_bddAbove hu
-- The empty-ball boundary has no hidden positive-radius assumption.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : IsBounded (f '' ball x 0) := by simp
-- Existing canonical continuity works without an inner product or completeness hypothesis.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : ConvexOn ℝ s f) :
    ContinuousOn f s := hf.continuousOn hs
-- Source recovery preserves the original shrink r-epsilon and NNReal constant.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [T0Space E]
    {f : E → ℝ} {x : E} {r ε : ℝ} (hf : ConvexOn ℝ (ball x r) f)
    (hu : BddAbove (f '' ball x r)) (hε : 0 < ε ∧ ε < r) :
    ∃ K : NNReal, LipschitzOnWith K f (ball x (r-ε)) :=
  OptlibRecovery.FiniteConvex.Lipschitz_of_UpperBounded hf hu hε
