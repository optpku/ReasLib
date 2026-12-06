/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Basic

/-!
# Variational least-squares objectives

On an open Euclidean domain, the objective adds a weighted extended-real penalty
to half the squared `L²` discrepancy. The penalty acts on the image of the input
under a supplied map from `Lᵖ` to `L¹`, and can be distributional total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The extended-real least-squares objective for `K`, datum `g`, and real weight `α`
adds half the squared `L²` residual norm to the weighted penalty `J (toL1 f)`.
Here `toL1` maps `Lᵖ(Ω)` to `L¹(Ω)`. -/
@[expose] def regularizedLeastSquaresPullback
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  fun f ↦ ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (toL1 f)

/-- At `f`, the penalized least-squares objective evaluates the penalty at `toL1 f`
and adds its weighted value to half the squared `L²` discrepancy. -/
theorem regularizedLeastSquaresPullback_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    regularizedLeastSquaresPullback toL1 K g α J f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (toL1 f) := rfl

/-- The least-squares objective whose penalty is the distributional total variation
of the image under `toL1`. -/
@[expose] def tvRegularizedLeastSquaresPullback
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  regularizedLeastSquaresPullback toL1 K g α totalVariation

/-- The total-variation objective at `f` is half the squared `L²` discrepancy
plus `α` times the distributional total variation of `toL1 f`. -/
theorem tvRegularizedLeastSquaresPullback_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    tvRegularizedLeastSquaresPullback toL1 K g α f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) +
        (α : EReal) * totalVariation (toL1 f) := rfl

end VariationalRegularization
