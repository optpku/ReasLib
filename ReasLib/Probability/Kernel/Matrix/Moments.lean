/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.TransitionMatrix.Moments
public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of stochastic matrix rows

The one-step drift is the mean of the next real state minus the current
state. For a stochastic matrix with at most three possible successors in
each row, the square-variation increment is the variance of the next state.
When the real state coordinate is injective and the possible successors
are specified, the drift and square-variation increments determine the
transition matrix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe v

namespace ProbabilityTheory

variable {E : Type v}

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] [Coe E ℝ]

/-- The first raw moment of the real state observable under each row of the matrix kernel. -/
@[expose] def transitionNextStateMean (p : E → E → ℝ≥0∞) : E → ℝ :=
  fun x ↦ ∫ y, (y : ℝ) ∂ discreteMatrixKernel p x

/-- The second raw moment of the real state observable under each row of the matrix kernel. -/
@[expose] def transitionNextStateSecondMoment (p : E → E → ℝ≥0∞) : E → ℝ :=
  fun x ↦ ∫ y, (y : ℝ) ^ (2 : ℕ) ∂ discreteMatrixKernel p x

/-- The one-step drift of the transition matrix `p` is the row mean of the next state
minus the current real state. -/
@[expose] def transitionDrift (p : E → E → ℝ≥0∞) : E → ℝ :=
  fun x ↦ transitionNextStateMean p x - (x : ℝ)

/-- The raw second moment minus the square of the mean of the next real state under each row.
For a stochastic row with finite support, this is the conditional variance of the increment. -/
@[expose] def transitionSquareVariationIncrement (p : E → E → ℝ≥0∞) : E → ℝ :=
  fun x ↦
    transitionNextStateSecondMoment p x - transitionNextStateMean p x ^ (2 : ℕ)

end

/-- A discrete matrix-kernel row is almost surely supported on any measurable set containing
every state with a nonzero entry in that row. -/
theorem ae_mem_discreteMatrixKernel_of_support
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} (x : E) {s : Set E} (hs : MeasurableSet s)
    (hrow : ∀ y : E, p x y ≠ 0 → y ∈ s) :
    ∀ᵐ y ∂ discreteMatrixKernel p x, y ∈ s := by
  classical
  rw [ae_iff]
  change discreteMatrixKernel p x sᶜ = 0
  rw [discreteMatrixKernel_apply_set p x sᶜ hs.compl]
  refine ENNReal.tsum_eq_zero.2 fun y ↦ ?_
  split_ifs with hy
  · by_contra hp
    exact hy (hrow y hp)
  · rfl

/-- The identity observable on a three-point row support is square
integrable under the corresponding row measure. -/
private lemma rowState_memLp_two [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (h_support : HasAtMostThreePointStepSupport p) (x : E) :
    MeasureTheory.MemLp (fun y : E ↦ (y : ℝ)) 2 (discreteMatrixKernel p x) := by
  rcases h_support x with ⟨a, b, c, hrow⟩
  let lo : ℝ := min (min (a : ℝ) (b : ℝ)) (c : ℝ)
  let hi : ℝ := max (max (a : ℝ) (b : ℝ)) (c : ℝ)
  have hAE_support :
      ∀ᵐ y ∂ (discreteMatrixKernel p x), y = a ∨ y = b ∨ y = c :=
    ae_mem_discreteMatrixKernel_of_support x MeasurableSet.of_discrete hrow
  have hAE_bounded :
      {y : E | (y : ℝ) ∈ Set.Icc lo hi} ∈ ae (discreteMatrixKernel p x) := by
    -- Proof comment: on the almost-sure support `{a, b, c}`, the identity observable is trapped
    -- between the minimum and maximum of those three real values.
    filter_upwards [hAE_support] with y hy
    rcases hy with rfl | rfl | rfl <;> simp [lo, hi]
  have hAEMeas :
      AEStronglyMeasurable (fun y : E ↦ (y : ℝ)) (discreteMatrixKernel p x) := by
    exact (Measurable.of_discrete : Measurable (fun y : E ↦ (y : ℝ))).aestronglyMeasurable
  have hfinite : IsFiniteMeasure (discreteMatrixKernel p x) :=
    ⟨by rw [discreteMatrixKernel_univ, hp x]; exact ENNReal.one_lt_top⟩
  exact @MeasureTheory.memLp_of_bounded E _ _ hfinite lo hi _ hAE_bounded hAEMeas 2

/-- Under the stochastic-row hypothesis, the canonical square-variation
increment is exactly the variance of the next-state identity observable under the row measure. -/
theorem transitionSquareVariationIncrement_eq_variance [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (h_support : HasAtMostThreePointStepSupport p) (x : E) :
    transitionSquareVariationIncrement p x =
      ProbabilityTheory.variance (fun y : E ↦ (y : ℝ)) (discreteMatrixKernel p x) := by
  have hmemLp :
      MeasureTheory.MemLp (fun y : E ↦ (y : ℝ)) 2 (discreteMatrixKernel p x) :=
    rowState_memLp_two hp h_support x
  -- Proof comment: `transitionSquareVariationIncrement` is the textbook second moment minus the
  -- square of the first moment, which matches the standard probability-space variance formula.
  have hprob : IsProbabilityMeasure (discreteMatrixKernel p x) :=
    ⟨by rw [discreteMatrixKernel_univ, hp x]⟩
  rw [@ProbabilityTheory.variance_eq_sub E _ _ hprob _ hmemLp]
  simp [transitionSquareVariationIncrement, transitionNextStateMean, transitionNextStateSecondMoment]

/-- The square-variation increment of a stochastic matrix with three-point row support is
nonnegative at every state. -/
theorem transitionSquareVariationIncrement_nonneg [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (h_support : HasAtMostThreePointStepSupport p) (x : E) :
    0 ≤ transitionSquareVariationIncrement p x := by
  -- Proof comment: identify the increment with a variance under the row measure and then invoke
  -- the general nonnegativity of variance.
  rw [transitionSquareVariationIncrement_eq_variance hp h_support x]
  exact ProbabilityTheory.variance_nonneg _ _

/-- Equal drifts at a fixed state force equality of the corresponding
next-state means. -/
private lemma transitionNextStateMean_eq_of_drift_eq [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p q : E → E → ℝ≥0∞} {x : E}
    (hd : transitionDrift p x = transitionDrift q x) :
    transitionNextStateMean p x = transitionNextStateMean q x := by
  -- Proof comment: both drifts subtract the same present-state term `(x : ℝ)`, so their equality
  -- is exactly equality of the two next-state means.
  dsimp [transitionDrift] at hd
  linarith

/-- Once the drifts agree at a state, equality of the square-variation
increments is equivalent to equality of the corresponding next-state second moments. -/
private lemma nextStateSecondMoment_eq_of_drift_variation
    [Countable E] [Coe E ℝ] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p q : E → E → ℝ≥0∞} {x : E}
    (hd : transitionDrift p x = transitionDrift q x)
    (hf : transitionSquareVariationIncrement p x = transitionSquareVariationIncrement q x) :
    transitionNextStateSecondMoment p x = transitionNextStateSecondMoment q x := by
  have hMean : transitionNextStateMean p x = transitionNextStateMean q x :=
    transitionNextStateMean_eq_of_drift_eq hd
  -- Proof comment: after rewriting the equal means, the two centered second moments differ only
  -- by their uncentered second moments.
  dsimp [transitionSquareVariationIncrement] at hf ⊢
  rw [hMean] at hf
  linarith

/-- An integrable observable on a discrete row measure integrates to
the corresponding weighted row series. -/
private lemma transitionRowIntegral_eq_tsum [Countable E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {x : E} {f : E → ℝ}
    (hf : Integrable f (discreteMatrixKernel p x)) :
    ∫ y, f y ∂ discreteMatrixKernel p x = ∑' y : E, (p x y).toReal * f y := by
  -- Proof comment: on a countable discrete state space, the Bochner integral is the countable
  -- sum of singleton masses times function values.
  calc
    ∫ y, f y ∂ discreteMatrixKernel p x
        = ∑' y : E, ((discreteMatrixKernel p x).real ({y} : Set E)) • f y := by
            simpa using
              (MeasureTheory.integral_countable (μ := discreteMatrixKernel p x) (f := f) hf)
    _ = ∑' y : E, (p x y).toReal * f y := by
          refine tsum_congr ?_
          intro y
          rw [Measure.real_def, discreteMatrixKernel_singleton]
          simp [smul_eq_mul]

/-- Under a three-point row-support hypothesis, every real-valued
observable is integrable against the corresponding row measure. -/
private lemma rowObservable_integrable_of_threePointSupport
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (h_support : HasAtMostThreePointStepSupport p) (x : E) (f : E → ℝ) :
    Integrable f (discreteMatrixKernel p x) := by
  rcases h_support x with ⟨a, b, c, hrow⟩
  let C : ℝ := max (max ‖f a‖ ‖f b‖) ‖f c‖
  have hAE_support :
      ∀ᵐ y ∂ (discreteMatrixKernel p x), y = a ∨ y = b ∨ y = c :=
    ae_mem_discreteMatrixKernel_of_support x MeasurableSet.of_discrete hrow
  have hAE_bound : ∀ᵐ y ∂ (discreteMatrixKernel p x), ‖f y‖ ≤ C := by
    -- Proof comment: once the row is supported on `{a, b, c}`, the observable can only take
    -- three values, so its norm is uniformly bounded there.
    filter_upwards [hAE_support] with y hy
    rcases hy with rfl | rfl | rfl <;> simp [C]
  have hfinite : IsFiniteMeasure (discreteMatrixKernel p x) :=
    ⟨by rw [discreteMatrixKernel_univ, hp x]; exact ENNReal.one_lt_top⟩
  have hconst : Integrable (fun _ : E ↦ C) (discreteMatrixKernel p x) :=
    integrable_const_iff.2 (Or.inr hfinite)
  refine Integrable.mono' hconst
    ((Measurable.of_discrete : Measurable f).aestronglyMeasurable) ?_
  filter_upwards [hAE_bound] with y hy
  simpa using hy

/-- With an injective real state observable and a common rowwise support of at most three states,
two stochastic rows with equal drift and square-variation increments are equal. -/
theorem transitionRow_eq_of_drift_variation [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (h_real : Function.Injective (fun x : E ↦ (x : ℝ)))
    {A : E → Set E} (hA : HasAtMostThreePointSet A)
    {p q : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (hq : IsStochasticMatrix q)
    (h_support_p : HasAtMostThreePointStepSupport p)
    (h_support_q : HasAtMostThreePointStepSupport q)
    (hpA : HasStepSupportWithin p A)
    (hqA : HasStepSupportWithin q A)
    {x : E}
    (hd : transitionDrift p x = transitionDrift q x)
    (hf :
      transitionSquareVariationIncrement p x = transitionSquareVariationIncrement q x) :
    p x = q x := by
  have hMean : transitionNextStateMean p x = transitionNextStateMean q x :=
    transitionNextStateMean_eq_of_drift_eq hd
  have hSecond : transitionNextStateSecondMoment p x = transitionNextStateSecondMoment q x :=
    nextStateSecondMoment_eq_of_drift_variation
      hd hf
  rcases hA x with ⟨a, b, c, hAx⟩
  have hpAx : ∀ y : E, p x y ≠ 0 → y = a ∨ y = b ∨ y = c := by
    intro y hy
    exact hAx (hpA hy)
  have hqAx : ∀ y : E, q x y ≠ 0 → y = a ∨ y = b ∨ y = c := by
    intro y hy
    exact hAx (hqA hy)
  have hpMeanIntegrable :
      Integrable (fun y : E ↦ (y : ℝ)) (discreteMatrixKernel p x) :=
    rowObservable_integrable_of_threePointSupport hp h_support_p x fun y : E ↦ (y : ℝ)
  have hqMeanIntegrable :
      Integrable (fun y : E ↦ (y : ℝ)) (discreteMatrixKernel q x) :=
    rowObservable_integrable_of_threePointSupport hq h_support_q x fun y : E ↦ (y : ℝ)
  have hpSecondIntegrable :
      Integrable (fun y : E ↦ (y : ℝ) ^ (2 : ℕ)) (discreteMatrixKernel p x) :=
    rowObservable_integrable_of_threePointSupport hp h_support_p x
      fun y : E ↦ (y : ℝ) ^ (2 : ℕ)
  have hqSecondIntegrable :
      Integrable (fun y : E ↦ (y : ℝ) ^ (2 : ℕ)) (discreteMatrixKernel q x) :=
    rowObservable_integrable_of_threePointSupport hq h_support_q x
      fun y : E ↦ (y : ℝ) ^ (2 : ℕ)
  have hMeanSeries :
      ∑' y : E, (y : ℝ) * (p x y).toReal = ∑' y : E, (y : ℝ) * (q x y).toReal := by
    have hpMeanTsum :
        transitionNextStateMean p x = ∑' y : E, (y : ℝ) * (p x y).toReal := by
      rw [transitionNextStateMean, transitionRowIntegral_eq_tsum hpMeanIntegrable]
      refine tsum_congr ?_
      intro y
      ring
    have hqMeanTsum :
        transitionNextStateMean q x = ∑' y : E, (y : ℝ) * (q x y).toReal := by
      rw [transitionNextStateMean, transitionRowIntegral_eq_tsum hqMeanIntegrable]
      refine tsum_congr ?_
      intro y
      ring
    simpa [hpMeanTsum, hqMeanTsum] using hMean
  have hSecondSeries :
      ∑' y : E, ((y : ℝ) ^ (2 : ℕ)) * (p x y).toReal =
        ∑' y : E, ((y : ℝ) ^ (2 : ℕ)) * (q x y).toReal := by
    have hpSecondTsum :
        transitionNextStateSecondMoment p x =
          ∑' y : E, ((y : ℝ) ^ (2 : ℕ)) * (p x y).toReal := by
      rw [transitionNextStateSecondMoment, transitionRowIntegral_eq_tsum hpSecondIntegrable]
      refine tsum_congr ?_
      intro y
      ring
    have hqSecondTsum :
        transitionNextStateSecondMoment q x =
          ∑' y : E, ((y : ℝ) ^ (2 : ℕ)) * (q x y).toReal := by
      rw [transitionNextStateSecondMoment, transitionRowIntegral_eq_tsum hqSecondIntegrable]
      refine tsum_congr ?_
      intro y
      ring
    simpa [hpSecondTsum, hqSecondTsum] using hSecond
  -- Proof comment: the reusable three-point moment-reconstruction lemma absorbs the one-point,
  -- two-point, and genuine three-point support degeneracies in one place.
  exact
    row_eq_of_threePointSupport_of_moments_eq
      (φ := fun y : E ↦ (y : ℝ)) h_real hp hq hpAx hqAx hMeanSeries hSecondSeries

/-- On a countable state space with an injective real state observable, a stochastic matrix with
a specified rowwise support of at most three states is determined by its drift and
square-variation density. -/
theorem transitionMatrix_eq_of_drift_variation [Countable E] [Coe E ℝ]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (h_real : Function.Injective (fun x : E ↦ (x : ℝ)))
    {A : E → Set E} (hA : HasAtMostThreePointSet A)
    {p q : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (hq : IsStochasticMatrix q)
    (hpA : HasStepSupportWithin p A)
    (hqA : HasStepSupportWithin q A)
    (hd : transitionDrift p = transitionDrift q)
    (hf :
      transitionSquareVariationIncrement p = transitionSquareVariationIncrement q) :
    p = q := by
  have h_support_p : HasAtMostThreePointStepSupport p := hA.hasAtMostThreePointStepSupport hpA
  have h_support_q : HasAtMostThreePointStepSupport q := hA.hasAtMostThreePointStepSupport hqA
  funext x
  exact
    transitionRow_eq_of_drift_variation
      h_real hA hp hq h_support_p h_support_q hpA hqA (congrFun hd x) (congrFun hf x)

end ProbabilityTheory
