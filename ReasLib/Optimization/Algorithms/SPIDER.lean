/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Data.PNat.Notation
public import ReasLib.Optimization.StochasticOracle

/-!
# The SPIDER gradient estimator

At refresh indices, SPIDER averages a fresh batch of stochastic gradients.
Between refreshes it adds an average of gradient differences, evaluating each
difference at the two successive points with the same sample.

The estimator is radially clipped to a Euclidean ball. Clipping is measurable
and cannot increase the distance to a true gradient lying in the ball. The
module also defines the estimation error and the sufficient inner batch-size
threshold used to control accumulated error.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SPIDER

universe u v

variable {n : ℕ} {Ξ : Type u} [MeasurableSpace Ξ]
variable {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {region : Set (EuclideanSpace ℝ (Fin n))}
variable {Ω : Type v}

/-- An inner SPIDER batch size `b` absorbs the accumulated gradient-error contribution
when it is at least twice the error-step weight times the refresh period `Q` times
the square of the mean-square Lipschitz constant. -/
@[expose] def SufficientInnerBatchSize (errorStepWeight : ℝ)
    (meanSquareLipschitz : ℝ≥0) (Q b : ℕ+) : Prop :=
  (b : ℝ) ≥ 2 * errorStepWeight * (Q : ℝ) * (meanSquareLipschitz : ℝ) ^ 2

/-- An inner batch size is sufficient exactly when it meets the real-valued threshold
for the given error-step weight, refresh period, and mean-square Lipschitz constant. -/
theorem sufficientInnerBatchSize_iff (errorStepWeight : ℝ)
    (meanSquareLipschitz : ℝ≥0) (Q b : ℕ+) :
    SufficientInnerBatchSize errorStepWeight meanSquareLipschitz Q b ↔
      (b : ℝ) ≥ 2 * errorStepWeight * (Q : ℝ) * (meanSquareLipschitz : ℝ) ^ 2 := Iff.rfl

/-- Radial projection of a Euclidean vector onto the closed ball of radius `G`. -/
@[expose] noncomputable def clip (G : ℝ≥0) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖z‖ ≤ G then z else ((G : ℝ) / ‖z‖) • z

/-- Radial clipping to the closed ball of radius `G` is measurable. -/
theorem measurable_clip (G : ℝ≥0) :
    Measurable (clip G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold clip
  apply Measurable.ite
  · exact measurableSet_le continuous_norm.measurable measurable_const
  · exact measurable_id
  · exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- Clipping fixes every vector already in the closed ball of radius `G`. -/
theorem clip_eq_self (G : ℝ≥0) (z : EuclideanSpace ℝ (Fin n))
    (hz : ‖z‖ ≤ G) :
    clip G z = z := by
  simp only [clip, ite_eq_left hz]

/-- The norm of a clipped vector is at most the clipping radius. -/
theorem norm_clip_le (G : ℝ≥0) (z : EuclideanSpace ℝ (Fin n)) :
    ‖clip G z‖ ≤ G := by
  by_cases hz : ‖z‖ ≤ (G : ℝ)
  · rw [clip_eq_self G z hz]
    exact hz
  · have hnormPositive : 0 < ‖z‖ := by
      exact lt_of_le_of_lt G.coe_nonneg (lt_of_not_ge hz)
    have hratioNonnegative : 0 ≤ (G : ℝ) / ‖z‖ := by
      positivity
    rw [clip, ite_eq_right hz, norm_smul, Real.norm_of_nonneg hratioNonnegative,
      div_mul_cancel₀ (G : ℝ) hnormPositive.ne']

/-- Clipping cannot increase distance from a vector in the clipping ball. -/
theorem norm_clip_sub_le (G : ℝ≥0) (z g : EuclideanSpace ℝ (Fin n))
    (hg : ‖g‖ ≤ G) :
    ‖clip G z - g‖ ≤ ‖z - g‖ := by
  by_cases hz : ‖z‖ ≤ (G : ℝ)
  · rw [clip_eq_self G z hz]
  · have hnormPositive : 0 < ‖z‖ := by
      exact lt_of_le_of_lt G.coe_nonneg (lt_of_not_ge hz)
    have hratioNonnegative : 0 ≤ (G : ℝ) / ‖z‖ := by
      positivity
    have hratioLeOne : (G : ℝ) / ‖z‖ ≤ 1 := by
      exact (div_le_one hnormPositive).2 (le_of_not_ge hz)
    have hscale : (G : ℝ) / ‖z‖ * ‖z‖ = G := by
      exact div_mul_cancel₀ (G : ℝ) hnormPositive.ne'
    have hinner : inner ℝ z g ≤ ‖z‖ * (G : ℝ) := by
      exact (real_inner_le_norm z g).trans
        (mul_le_mul_of_nonneg_left hg (norm_nonneg z))
    have hfactorNonnegative : 0 ≤ 1 - (G : ℝ) / ‖z‖ := sub_nonneg.mpr hratioLeOne
    have hscaledSquare : (G : ℝ) / ‖z‖ * ‖z‖ ^ 2 = (G : ℝ) * ‖z‖ := by
      rw [pow_two, ← mul_assoc, hscale]
    have hradius := mul_le_mul_of_nonneg_left (le_of_not_ge hz) (norm_nonneg z)
    have hbracketNonnegative :
        0 ≤ (1 + (G : ℝ) / ‖z‖) * ‖z‖ ^ 2 - 2 * inner ℝ z g := by
      nlinarith only [hscaledSquare, hradius, hinner]
    have hproductNonnegative := mul_nonneg hfactorNonnegative hbracketNonnegative
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [clip, ite_eq_right hz, norm_sub_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hratioNonnegative, real_inner_smul_left]
    nlinarith only [hproductNonnegative]

/-- Averaging a positive-size batch after subtracting a fixed vector equals the
batch average minus that vector. -/
private theorem batchAverage_sub
    (batch : ℕ+) (value : ℕ → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, (value i - a) =
      (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value i - a := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  have hbatch : (batch : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hbatch, one_smul]

/-- The recursive SPIDER raw gradient estimate, using a fresh batch at refresh
indices and same-sample gradient differences at all other indices. -/
@[expose] noncomputable def rawEstimate
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, ω =>
      (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
        oracle.sampleGradient (point 0 ω) (sample 0 i ω)
  | k + 1, ω =>
      if (k + 1) % Q = 0 then
        (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
          oracle.sampleGradient (point (k + 1) ω) (sample (k + 1) i ω)
      else
        rawEstimate oracle point sample Q B b k ω +
          (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
            (oracle.sampleGradient (point (k + 1) ω) (sample (k + 1) i ω) -
              oracle.sampleGradient (point k ω) (sample (k + 1) i ω))

/-- At a refresh index, the raw estimate is the average of the fresh `B`-sample
batch. -/
theorem rawEstimate_of_refresh
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+) (k : ℕ) (ω : Ω)
    (hk : k % Q = 0) :
    rawEstimate oracle point sample Q B b k ω =
      (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
        oracle.sampleGradient (point k ω) (sample k i ω) := by
  cases k with
  | zero => rfl
  | succ k => simp only [rawEstimate, hk, ite_eq_left]

/-- At a nonrefresh positive index, the raw estimate adds the average of
same-sample gradient differences to the preceding estimate. -/
theorem rawEstimate_of_update
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+) (k : ℕ) (ω : Ω)
    (hk : (k + 1) % Q ≠ 0) :
    rawEstimate oracle point sample Q B b (k + 1) ω =
      rawEstimate oracle point sample Q B b k ω +
        (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
          (oracle.sampleGradient (point (k + 1) ω) (sample (k + 1) i ω) -
            oracle.sampleGradient (point k ω) (sample (k + 1) i ω)) := by
  simp [rawEstimate, hk]

/-- The projected SPIDER gradient estimate obtained by clipping the raw estimate. -/
@[expose] noncomputable def estimate (G : ℝ≥0)
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  clip G (rawEstimate oracle point sample Q B b k ω)

/-- The projected estimate is clipping applied to the recursive raw estimate. -/
theorem estimate_apply (G : ℝ≥0)
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+)
    (k : ℕ) (ω : Ω) :
    estimate G oracle point sample Q B b k ω =
      clip G (rawEstimate oracle point sample Q B b k ω) := rfl

/-- The projected SPIDER gradient error relative to the deterministic objective. -/
@[expose] noncomputable def error (G : ℝ≥0)
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  estimate G oracle point sample Q B b k ω - gradient f (point k ω)

/-- The SPIDER error is the projected estimate minus the deterministic gradient. -/
theorem error_apply (G : ℝ≥0)
    (oracle : EqualityConstrained.StochasticOracle f region ν)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (Q B b : ℕ+)
    (k : ℕ) (ω : Ω) :
    error G oracle point sample Q B b k ω =
      estimate G oracle point sample Q B b k ω - gradient f (point k ω) := rfl

end SPIDER

end
