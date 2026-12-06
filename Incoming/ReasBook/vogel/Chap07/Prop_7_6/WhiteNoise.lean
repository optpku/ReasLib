/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.WhiteNoise

/-!
# Semidiscrete white noise

The model specifies finite second moment, zero Bochner mean, and isotropic
uncentered second-moment matrix `σ ^ 2 • 1`. Under a probability measure, the
expected squared norm equals the trace of the second-moment matrix, hence
the trace of `σ ^ 2 • 1`.
-/

universe u v

/- vogel | Chap07.Prop_7_6 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_6.WhiteNoise
Proposition 7.6 uses this semidiscrete white-noise model.
-/
#check (@_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n],
    MeasureTheory.Measure Ω → (Ω → EuclideanSpace ℝ n) → ℝ → Prop)

/- Finite second moment, zero Bochner mean, and isotropic second-moment matrix
give the white-noise model used in Proposition 7.6. -/
#check (@_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel.ofAssumptions :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    MeasureTheory.MemLp η 2 μ →
    (∫ ω, η ω ∂μ) = 0 →
    ProbabilityTheory.secondMomentMatrix μ η = σ ^ 2 • (1 : Matrix n n ℝ) →
    FilterRegularization.HasSemidiscreteWhiteNoiseModel μ η σ)

/- The model gives the expected squared norm as the trace of its second-moment
matrix by the formula from Proposition 4.29. -/
#check (@_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel.expected_sqNorm_eq_trace_secondMoment :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    FilterRegularization.HasSemidiscreteWhiteNoiseModel μ η σ →
    (∫ ω, ‖η ω‖ ^ 2 ∂μ) = Matrix.trace (ProbabilityTheory.secondMomentMatrix μ η))

/- Under the white-noise model, the expected squared noise norm equals the
trace of the isotropic matrix `σ ^ 2 • 1`. -/
#check (@_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel.expected_sqNorm_eq_trace_isotropic :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    FilterRegularization.HasSemidiscreteWhiteNoiseModel μ η σ →
    (∫ ω, ‖η ω‖ ^ 2 ∂μ) = Matrix.trace (σ ^ 2 • (1 : Matrix n n ℝ))
)
