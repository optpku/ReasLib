/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.SecondMomentMatrix.Trace

/-!
# Expected squared norm and second moments

The trace of the uncentered second-moment matrix gives the integral of the squared
Euclidean norm, and hence the expected squared norm under a probability measure.
-/

universe u v

/- vogel | Chap04.Prop_4_29 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Prop_4_29
Proposition 4.29. If a finite real random vector has finite expected squared components, then
the expected squared Euclidean norm of `X` equals the trace of its uncentered second-moment matrix
`secondMomentMatrix μ X`. This is the probability-measure specialization of
`ProbabilityTheory.integral_norm_sq_eq_trace_secondMomentMatrix`. -/
#check (_root_.ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix :
  ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (_ : MeasureTheory.MemLp X 2 μ),
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (ProbabilityTheory.secondMomentMatrix μ X))

/- Under a finite measure, the integral of the squared Euclidean norm of a square-integrable
random vector equals the trace of its uncentered second-moment matrix `secondMomentMatrix μ X`. -/
#check (_root_.ProbabilityTheory.integral_norm_sq_eq_trace_secondMomentMatrix :
  ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (_ : MeasureTheory.MemLp X 2 μ),
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (ProbabilityTheory.secondMomentMatrix μ X))
