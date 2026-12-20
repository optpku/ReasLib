/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Almost-everywhere convergence from summable deviations

Borel–Cantelli gives almost-everywhere convergence to a prescribed limit when the
measures of the deviation events are summable at each positive threshold. For
real-valued functions, summable `Lᵖ` norms of the deviations suffice when
`1 ≤ p < ∞`. On a σ-finite space the event criterion can be checked on every
finite measurable set. A related criterion for successive increments gives
pointwise Cauchy sequences almost everywhere and yields a measurable limit in a
complete separable metric Borel space.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Raising each term of a summable nonnegative real sequence to a power
`q ≥ 1` preserves summability. -/
private lemma summable_rpow_of_nonneg
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hSum : Summable a) {q : ℝ} (hq : 1 ≤ q) :
    Summable (fun n ↦ a n ^ q) := by
  have hZero : Tendsto a atTop (𝓝 0) := hSum.tendsto_atTop_zero
  have hEventuallyLtOne : ∀ᶠ n in atTop, a n < 1 := by
    exact hZero (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rcases eventually_atTop.1 hEventuallyLtOne with ⟨N, hN⟩
  have hTail : Summable (fun n ↦ a (n + N)) :=
    (_root_.summable_nat_add_iff N).2 hSum
  have hTailLe : ∀ n, a (n + N) ^ q ≤ a (n + N) := by
    intro n
    exact Real.rpow_le_self_of_le_one (ha _) (le_of_lt (hN _ (Nat.le_add_left N n))) hq
  have hTailRpow : Summable (fun n ↦ a (n + N) ^ q) :=
    Summable.of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (ha _) _)
      hTailLe
      hTail
  exact (_root_.summable_nat_add_iff N).1 hTailRpow

/-- If the measures of the events where the distance from a given function exceeds any fixed
positive threshold have finite sum, the sequence converges pointwise almost everywhere. -/
theorem ae_tendsto_of_summable_dist_events (μ : Measure Ω)
    {E : Type v} [MetricSpace E] {fSeq : ℕ → Ω → E} {f : Ω → E}
    (hSeries : ∀ ε : ℝ, 0 < ε →
      (∑' n, μ {ω | ε < dist (f ω) (fSeq n ω)}) < ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  have hThresholds : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      dist (fSeq n ω) (f ω) ≤ (1 : ℝ) / (k + 1) := by
    rw [ae_all_iff]
    intro k
    let ε : ℝ := (1 : ℝ) / (k + 1)
    have hε : 0 < ε := by positivity
    -- Borel–Cantelli eliminates each threshold separately.
    have hAvoid : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ {ω | ε < dist (f ω) (fSeq n ω)} :=
      ae_eventually_notMem (hSeries ε hε).ne
    filter_upwards [hAvoid] with ω hω
    exact hω.mono fun n hn ↦ by
      rw [dist_comm]
      exact le_of_not_gt hn
  -- The thresholds tend to zero, so the eventual bounds give metric convergence.
  filter_upwards [hThresholds] with ω hω
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rcases eventually_atTop.1 (hω k) with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ lt_of_le_of_lt (hN n hn) hk⟩

/-- On a finite measurable set, summable deviation-event measures at every positive
threshold imply pointwise convergence almost everywhere for the restricted measure. -/
private lemma ae_tendsto_restrict_of_summable_dist_events
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure Ω} {A : Set Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (hA : MeasurableSet A) (_hA_fin : μ A < ∞)
    (_hMeasSeq : ∀ n, Measurable (fSeq n))
    (_hMeas : Measurable f)
    (hSeries : ∀ ε : ℝ, 0 < ε →
      (∑' n, μ (A ∩ {ω | ε < dist (f ω) (fSeq n ω)})) < ∞) :
    ∀ᵐ ω ∂μ.restrict A, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  refine ae_tendsto_of_summable_dist_events (μ.restrict A) fun ε hε ↦ ?_
  simpa only [Measure.restrict_apply' hA, Set.inter_comm] using hSeries ε hε

/-- On a finite measurable set, a summable series of measures of successive
increments exceeding summable tolerances implies that the sequence is pointwise Cauchy
almost everywhere for the restricted measure. -/
private lemma ae_cauchySeq_restrict_of_summable_step_events
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure Ω} {A : Set Ω} {fSeq : ℕ → Ω → E} (εSeq : ℕ → NNReal)
    (hA : MeasurableSet A) (_hA_fin : μ A < ∞)
    (_hMeasSeq : ∀ n, Measurable (fSeq n))
    (hSummable : Summable (fun n ↦ (εSeq n : ℝ)))
    (hSeries :
      (∑' n, μ (A ∩ {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)})) < ∞) :
    ∀ᵐ ω ∂μ.restrict A, CauchySeq (fun n ↦ fSeq n ω) := by
  let bad : ℕ → Set Ω := fun n ↦
    {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)}
  have hBad_ae :
      ∀ᵐ ω ∂μ.restrict A, ∀ᶠ n in atTop, ω ∉ bad n := by
    have hBad_ne_top : (∑' n, (μ.restrict A) (bad n)) ≠ ∞ := by
      simpa only [bad, Measure.restrict_apply' hA, Set.inter_comm] using hSeries.ne
    simpa [bad] using (ae_eventually_notMem hBad_ne_top : ∀ᵐ ω ∂μ.restrict A, _)
  filter_upwards [hBad_ae] with ω hω
  rcases eventually_atTop.1 hω with ⟨N, hN⟩
  have hTail :
      ∀ n,
        dist (fSeq (n + N) ω) (fSeq (n.succ + N) ω) ≤ εSeq (n + N) := by
    intro n
    have hNot : ω ∉ bad (n + N) := hN (n + N) (Nat.le_add_left N n)
    exact le_of_not_gt <| by
      simpa [bad, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hNot
  have hTailSummable : Summable (fun n ↦ (εSeq (n + N) : ℝ)) :=
    (_root_.summable_nat_add_iff N).2 hSummable
  have hTailCauchy : CauchySeq (fun n ↦ fSeq (n + N) ω) :=
    cauchySeq_of_dist_le_of_summable _ hTail hTailSummable
  -- Once one tail is Cauchy, the whole sequence is Cauchy.
  exact (cauchySeq_shift N).1 hTailCauchy

/-- For a sigma-finite measure, if the measures of successive increments exceeding
summable tolerances form a summable series on every finite measurable set, the sequence of
measurable maps is pointwise Cauchy almost everywhere. -/
theorem ae_cauchySeq_of_summable_step_events_on_finite_sets (μ : Measure Ω)
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E]
    [SigmaFinite μ] {fSeq : ℕ → Ω → E} (εSeq : ℕ → NNReal)
    (hMeasSeq : ∀ n, Measurable (fSeq n))
    (hSummable : Summable (fun n ↦ (εSeq n : ℝ)))
    (hSeries : ∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
      (∑' n, μ (A ∩ {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)})) < ∞) :
    ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ fSeq n ω) := by
  refine ae_of_forall_measure_lt_top_ae_restrict (fun ω ↦ CauchySeq (fun n ↦ fSeq n ω)) ?_
  intro A hA hA_fin
  exact ae_cauchySeq_restrict_of_summable_step_events εSeq hA hA_fin hMeasSeq hSummable
    (hSeries A hA hA_fin)

/-- A sequence that is pointwise Cauchy almost everywhere in a complete metric
space has an almost-everywhere pointwise limit. -/
private lemma exists_ae_limit_of_ae_cauchySeq
    {E : Type v} [MetricSpace E] [CompleteSpace E]
    {μ : Measure Ω} {fSeq : ℕ → Ω → E}
    (hCauchy : ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ fSeq n ω)) :
    ∃ f : Ω → E, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  classical
  let f : Ω → E := fun ω ↦
    if hω : CauchySeq (fun n ↦ fSeq n ω) then
      Classical.choose (cauchySeq_tendsto_of_complete hω)
    else
      fSeq 0 ω
  refine ⟨f, ?_⟩
  -- Pick the pointwise limit on the Cauchy set and keep an arbitrary fallback
  -- value on the null complement.
  filter_upwards [hCauchy] with ω hω
  simpa [f, hω] using Classical.choose_spec (cauchySeq_tendsto_of_complete hω)

/-- For real-valued functions in `Lᵖ` with `1 ≤ p < ∞`, summable `Lᵖ` deviations
from a fixed function imply that the real measures of the events where the absolute deviation
reaches a fixed positive threshold are summable. -/
private lemma summable_measureReal_dist_events_of_summable_lpNorm
    (μ : Measure Ω) {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_ne_top : p ≠ ∞)
    (hMemLpSeq : ∀ n, MemLp (fSeq n) p μ) (hMemLp : MemLp f p μ)
    (hLpSummable : Summable (fun n ↦ lpNorm (fSeq n - f) p μ))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n ↦ (μ {ω | ε ≤ |fSeq n ω - f ω|}).toReal) := by
  have hp_ne_zero : p ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hp_toReal : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_mono hp_ne_top hp)
  have hLpPowSummable :
      Summable (fun n ↦ lpNorm (fSeq n - f) p μ ^ p.toReal) :=
    summable_rpow_of_nonneg (fun n ↦ lpNorm_nonneg) hLpSummable hp_toReal
  have hScaledSummable :
      Summable (fun n ↦ ε⁻¹ ^ p.toReal * (lpNorm (fSeq n - f) p μ ^ p.toReal)) := by
    simpa [mul_comm] using hLpPowSummable.mul_left (ε⁻¹ ^ p.toReal)
  refine Summable.of_nonneg_of_le (fun n ↦ ENNReal.toReal_nonneg) ?_ hScaledSummable
  intro n
  let g : Ω → ℝ := fun ω ↦ fSeq n ω - f ω
  have hMemLpSub : MemLp g p μ := (hMemLpSeq n).sub hMemLp
  have hMeasureLeEnorm :
      μ {ω | ENNReal.ofReal ε ≤ ‖g ω‖ₑ} ≤
        (ENNReal.ofReal ε)⁻¹ ^ p.toReal * eLpNorm g p μ ^ p.toReal := by
    exact meas_ge_le_mul_pow_eLpNorm_enorm μ hp_ne_zero hp_ne_top
      (by positivity) (by simp)
  have hEvent : {ω | ENNReal.ofReal ε ≤ ‖g ω‖ₑ} = {ω | ε ≤ |g ω|} := by
    ext ω
    change ENNReal.ofReal ε ≤ ‖g ω‖ₑ ↔ ε ≤ |g ω|
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg (g ω))]
  have hMeasureLe :
      μ {ω | ε ≤ |g ω|} ≤
        (ENNReal.ofReal ε)⁻¹ ^ p.toReal * eLpNorm g p μ ^ p.toReal := by
    -- Chebyshev–Markov controls the deviation-event measure by the `Lᵖ` norm.
    rw [← hEvent]
    exact hMeasureLeEnorm
  have hRight_ne_top :
      ((ENNReal.ofReal ε)⁻¹ ^ p.toReal * eLpNorm g p μ ^ p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (by positivity)))
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hMemLpSub.eLpNorm_lt_top.ne)
  have hScaleToReal :
      (((ENNReal.ofReal ε)⁻¹ ^ p.toReal).toReal) = ε⁻¹ ^ p.toReal := by
    calc
      (((ENNReal.ofReal ε)⁻¹ ^ p.toReal).toReal)
          = (((ENNReal.ofReal ε)⁻¹).toReal) ^ p.toReal := by
            simpa using
              (ENNReal.toReal_rpow ((ENNReal.ofReal ε)⁻¹) (p.toReal)).symm
      _ = ε⁻¹ ^ p.toReal := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hε.le]
  have hNormToReal :
      ((eLpNorm g p μ) ^ p.toReal).toReal = lpNorm g p μ ^ p.toReal := by
    calc
      ((eLpNorm g p μ) ^ p.toReal).toReal = (eLpNorm g p μ).toReal ^ p.toReal := by
        simpa using
          (ENNReal.toReal_rpow (eLpNorm g p μ) (p.toReal)).symm
      _ = lpNorm g p μ ^ p.toReal := by
        rw [toReal_eLpNorm]
  -- Convert the ENNReal bound to a real-valued comparison so summability can be
  -- handled by `Summable.of_nonneg_of_le`.
  calc
    (μ {ω | ε ≤ |g ω|}).toReal
        ≤ (((ENNReal.ofReal ε)⁻¹ ^ p.toReal) *
            (eLpNorm g p μ ^ p.toReal)).toReal :=
      ENNReal.toReal_mono hRight_ne_top hMeasureLe
    _ = (((ENNReal.ofReal ε)⁻¹ ^ p.toReal).toReal) *
          ((eLpNorm g p μ ^ p.toReal).toReal) := by
      rw [ENNReal.toReal_mul]
    _ = ε⁻¹ ^ p.toReal * lpNorm g p μ ^ p.toReal := by
      rw [hScaleToReal, hNormToReal]

/-- For real-valued functions in `Lᵖ` with `1 ≤ p < ∞`, summable `Lᵖ` deviations
from a fixed function imply that the extended measures of the events where the absolute deviation
reaches a fixed positive threshold have finite sum. -/
private lemma tsum_measure_dist_events_ne_top_of_summable_lpNorm
    (μ : Measure Ω) {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_ne_top : p ≠ ∞)
    (hMemLpSeq : ∀ n, MemLp (fSeq n) p μ) (hMemLp : MemLp f p μ)
    (hLpSummable : Summable (fun n ↦ lpNorm (fSeq n - f) p μ))
    {ε : ℝ} (hε : 0 < ε) :
    (∑' n, μ {ω | ε ≤ |fSeq n ω - f ω|}) ≠ ∞ := by
  let bad : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |fSeq n ω - f ω|}
  have hSummable :
      Summable (fun n ↦ (μ (bad n)).toReal) := by
    simpa [bad] using
      summable_measureReal_dist_events_of_summable_lpNorm μ hp hp_ne_top hMemLpSeq hMemLp
        hLpSummable hε
  have hBad_eq : ∀ n, μ (bad n) = ENNReal.ofReal ((μ (bad n)).toReal) := by
    intro n
    let g : Ω → ℝ := fun ω ↦ fSeq n ω - f ω
    have hp_ne_zero : p ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    have hMemLpSub : MemLp g p μ := (hMemLpSeq n).sub hMemLp
    have hEvent : {ω | ENNReal.ofReal ε ≤ ‖g ω‖ₑ} = bad n := by
      ext ω
      change ENNReal.ofReal ε ≤ ‖g ω‖ₑ ↔ ε ≤ |g ω|
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg (g ω))]
    have hBad_lt_top : μ (bad n) < ∞ := by
      rw [← hEvent]
      exact hMemLpSub.meas_ge_lt_top'_enorm hp_ne_zero hp_ne_top (by positivity) (by simp)
    -- Finiteness lets `ofReal` recover each event measure from its real value.
    rw [ENNReal.ofReal_toReal hBad_lt_top.ne]
  -- Convert the already summable real-valued bad-event series to an ENNReal series
  -- and then rewrite each term back to the original measure.
  have hSeriesEq :
      (fun n ↦ μ (bad n)) = fun n ↦ ENNReal.ofReal ((μ (bad n)).toReal) := by
    funext n
    exact hBad_eq n
  rw [hSeriesEq]
  exact hSummable.tsum_ofReal_ne_top

/-- Measurable real-valued functions in `Lᵖ` with `1 ≤ p < ∞` converge
almost everywhere to a given measurable `Lᵖ` function if the `Lᵖ` norms of their deviations
from it are summable. -/
theorem ae_tendsto_of_summable_lpNorm_sub (μ : Measure Ω) {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ}
    {p : ℝ≥0∞}
    (hMeasSeq : ∀ n, Measurable (fSeq n)) (hMeas : Measurable f) (hp : 1 ≤ p)
    (hp_ne_top : p ≠ ∞)
    (hMemLpSeq : ∀ n, MemLp (fSeq n) p μ) (hMemLp : MemLp f p μ)
    (hSummable : Summable (fun n ↦ lpNorm (fSeq n - f) p μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  refine ae_tendsto_of_summable_dist_events μ fun ε hε ↦ ?_
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum
    (g := fun n ↦ μ {ω | ε ≤ |fSeq n ω - f ω|}) fun n ↦ measure_mono ?_) ?_
  · intro ω hω
    change ε < dist (f ω) (fSeq n ω) at hω
    change ε ≤ |fSeq n ω - f ω|
    rw [dist_comm, Real.dist_eq] at hω
    exact hω.le
  · exact lt_top_iff_ne_top.2
      (tsum_measure_dist_events_ne_top_of_summable_lpNorm μ hp hp_ne_top hMemLpSeq
        hMemLp hSummable hε)

/-- For a sigma-finite measure, measurable maps into a separable metric Borel space
converge almost everywhere to a measurable limit if, at each positive threshold, the deviation-event
measures form a summable series on every finite measurable set. -/
theorem ae_tendsto_of_summable_dist_events_on_finite_sets (μ : Measure Ω)
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [SigmaFinite μ] {fSeq : ℕ → Ω → E} {f : Ω → E}
    (hMeasSeq : ∀ n, Measurable (fSeq n)) (hMeas : Measurable f)
    (hSeries : ∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
      ∀ ε : ℝ, 0 < ε →
        (∑' n, μ (A ∩ {ω | ε < dist (f ω) (fSeq n ω)})) < ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  refine ae_of_forall_measure_lt_top_ae_restrict (fun ω ↦
    Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) ?_
  intro A hA hA_fin
  exact ae_tendsto_restrict_of_summable_dist_events hA hA_fin hMeasSeq hMeas (hSeries A hA hA_fin)

/-- Measurable maps into a complete separable metric Borel space have a pointwise
limit almost everywhere for a sigma-finite measure if the measures of successive increments
exceeding summable tolerances form a summable series on every finite measurable set. -/
theorem exists_ae_limit_of_summable_step_events_on_finite_sets (μ : Measure Ω)
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E] [SigmaFinite μ] {fSeq : ℕ → Ω → E}
    (εSeq : ℕ → NNReal) (hMeasSeq : ∀ n, Measurable (fSeq n))
    (hSummable : Summable (fun n ↦ (εSeq n : ℝ)))
    (hSeries : ∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
      (∑' n, μ (A ∩ {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)})) < ∞) :
    ∃ f : Ω → E, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  have hCauchy : ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ fSeq n ω) :=
    ae_cauchySeq_of_summable_step_events_on_finite_sets μ εSeq hMeasSeq hSummable hSeries
  -- once the step events give an almost-everywhere Cauchy property, completeness
  -- upgrades it to an almost-everywhere pointwise limit.
  exact exists_ae_limit_of_ae_cauchySeq hCauchy

/-- Measurable maps into a complete separable metric Borel space have a measurable
almost-everywhere pointwise limit for a sigma-finite measure if the measures of successive
increments exceeding summable tolerances form a summable series on every finite measurable set. -/
theorem exists_measurable_ae_limit_of_summable_step_events_on_finite_sets (μ : Measure Ω)
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E] [SigmaFinite μ] {fSeq : ℕ → Ω → E}
    (εSeq : ℕ → NNReal) (hMeasSeq : ∀ n, Measurable (fSeq n))
    (hSummable : Summable (fun n ↦ (εSeq n : ℝ)))
    (hSeries : ∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
      (∑' n, μ (A ∩ {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)})) < ∞) :
    ∃ f : Ω → E, Measurable f ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  have hCauchy : ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ fSeq n ω) :=
    ae_cauchySeq_of_summable_step_events_on_finite_sets μ εSeq hMeasSeq hSummable hSeries
  have hAeLimit :
      ∀ᵐ ω ∂μ, ∃ l : E, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 l) := by
    -- completeness turns the almost-everywhere Cauchy property into an almost-
    -- everywhere existence of pointwise limits.
    filter_upwards [hCauchy] with ω hω
    exact cauchySeq_tendsto_of_complete hω
  have hAEMeasSeq : ∀ n, AEMeasurable (fSeq n) μ := fun n ↦ (hMeasSeq n).aemeasurable
  -- use the measurable-limit theorem to choose the almost-everywhere limit in a
  -- measurable way.
  exact measurable_limit_of_tendsto_metrizable_ae hAEMeasSeq hAeLimit

/-- Three sufficient conditions for almost-everywhere convergence are summable
real-valued `Lᵖ` deviations from a given function, summable deviation-event measures on every
finite measurable set for a sigma-finite measure, and summable successive-increment event
measures on those sets with summable tolerances. The increment criterion gives a measurable
limit in a complete separable metric Borel space. -/
theorem ae_convergence_of_summable_deviations :
    (∀ (μ : Measure Ω) {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ} {p : ℝ≥0∞},
      (∀ n, Measurable (fSeq n)) → Measurable f → 1 ≤ p → p ≠ ∞ →
      (∀ n, MemLp (fSeq n) p μ) → MemLp f p μ →
      Summable (fun n ↦ lpNorm (fSeq n - f) p μ) →
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) ∧
    (∀ (μ : Measure Ω) [SigmaFinite μ] {E : Type v} [MetricSpace E] [MeasurableSpace E]
        [BorelSpace E] [TopologicalSpace.SeparableSpace E] {fSeq : ℕ → Ω → E} {f : Ω → E},
      (∀ n, Measurable (fSeq n)) → Measurable f →
      (∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
        ∀ ε : ℝ, 0 < ε →
          (∑' n, μ (A ∩ {ω | ε < dist (f ω) (fSeq n ω)})) < ∞) →
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) ∧
    (∀ (μ : Measure Ω) [SigmaFinite μ] {E : Type v} [MetricSpace E] [MeasurableSpace E]
        [BorelSpace E] [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
        {fSeq : ℕ → Ω → E} (εSeq : ℕ → NNReal),
      (∀ n, Measurable (fSeq n)) →
      Summable (fun n ↦ (εSeq n : ℝ)) →
      (∀ A : Set Ω, MeasurableSet A → μ A < ∞ →
        (∑' n, μ (A ∩ {ω | (εSeq n : ℝ) < dist (fSeq n ω) (fSeq (n + 1) ω)})) < ∞) →
      ∃ f : Ω → E, Measurable f ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ fSeq f p hMeasSeq hMeas hp hp_ne_top hMemLpSeq hMemLp hSummable
    -- clause `(i)` is exactly the previously established real-valued helper.
    exact ae_tendsto_of_summable_lpNorm_sub μ hMeasSeq hMeas hp hp_ne_top hMemLpSeq hMemLp hSummable
  · intro μ _ E _ _ _ _ fSeq f hMeasSeq hMeas hSeries
    -- clause `(ii)` is just the finite-slice globalization helper.
    exact ae_tendsto_of_summable_dist_events_on_finite_sets μ hMeasSeq hMeas hSeries
  · intro μ _ E _ _ _ _ _ fSeq εSeq hMeasSeq hSummable hSeries
    -- clause `(iii)` packages the measurable limit produced by completeness.
    exact exists_measurable_ae_limit_of_summable_step_events_on_finite_sets μ εSeq hMeasSeq hSummable hSeries

end MeasureTheory
