/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.PoissonGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Poisson–Gaussian data for finite linear inverse problems

The observation model combines coordinatewise Poisson counts with centered Gaussian
noise and allows distinct finite index types for the unknown and the data.
-/

public section

open scoped NNReal

namespace PoissonInverse

/-- A finite linear Poisson–Gaussian data model has independent observed coordinates.
Each coordinate has the law of the sum of a Poisson count and independent centered
Gaussian noise of variance `σ2`. The Poisson rate equals the corresponding matrix prediction. -/
abbrev HasPoissonGaussianDataModel
    {Ω : Type _} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (K : Matrix m n ℝ)
    (fTrue : EuclideanSpace ℝ n) (rate : m → ℝ≥0)
    (σ2 : ℝ≥0) (d : Ω → EuclideanSpace ℝ m) : Prop :=
  (∀ i : m, (rate i : ℝ) = Matrix.toEuclideanLin K fTrue i) ∧
    ProbabilityTheory.iIndepFun (fun i ω ↦ d ω i) μ ∧
      ∀ i : m,
        ProbabilityTheory.HasLaw (fun ω ↦ d ω i)
          (Blur2D.pixelNoiseLaw (rate i) σ2) μ

/-- The finite Poisson–Gaussian observation model is equivalent to rate agreement with
the matrix prediction, independence of the observed coordinates, and the specified
Poisson–Gaussian marginal laws. -/
@[simp] theorem hasPoissonGaussianDataModel_iff
    {Ω : Type _} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {K : Matrix m n ℝ}
    {fTrue : EuclideanSpace ℝ n} {rate : m → ℝ≥0}
    {σ2 : ℝ≥0} {d : Ω → EuclideanSpace ℝ m} :
    HasPoissonGaussianDataModel μ K fTrue rate σ2 d ↔
      (∀ i : m, (rate i : ℝ) = Matrix.toEuclideanLin K fTrue i) ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ d ω i) μ ∧
          ∀ i : m,
            ProbabilityTheory.HasLaw (fun ω ↦ d ω i)
              (Blur2D.pixelNoiseLaw (rate i) σ2) μ :=
  Iff.rfl

end PoissonInverse
