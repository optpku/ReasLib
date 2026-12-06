/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Distributions.Poisson

/-!
# Finite Poisson product laws

The Poisson vector law is the finite product of the scalar Poisson laws with the
given coordinate rates. Its singleton masses factor into the coordinate masses,
and equality of two such product laws is equivalent to equality of their rate vectors.
-/

open scoped BigOperators ProbabilityTheory NNReal

universe v

/- vogel | Chap04.Example_4_14 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_14.PoissonVector -/
#check (@_root_.ProbabilityTheory.poissonVector.{v} :
  ∀ {ι : Type v} [Fintype ι], (ι → ℝ≥0) → MeasureTheory.Measure (ι → ℝ))

#check (@_root_.ProbabilityTheory.poissonVector_eq_pi.{v} :
  ∀ {ι : Type v} [Fintype ι] (rate : ι → ℝ≥0),
    ProbabilityTheory.poissonVector rate = MeasureTheory.Measure.pi (fun i ↦ Po(ℝ, rate i)))

#check (@_root_.ProbabilityTheory.poissonVector_apply_singleton.{v} :
  ∀ {ι : Type v} [Fintype ι] (rate : ι → ℝ≥0) (x : ι → ℝ),
    ProbabilityTheory.poissonVector rate {x} = ∏ i, Po(ℝ, rate i) {x i})

#check (@_root_.ProbabilityTheory.poissonVector_eq_iff.{v} :
  ∀ {ι : Type v} [Fintype ι] {rate₁ rate₂ : ι → ℝ≥0},
    ProbabilityTheory.poissonVector rate₁ = ProbabilityTheory.poissonVector rate₂ ↔ rate₁ = rate₂)
