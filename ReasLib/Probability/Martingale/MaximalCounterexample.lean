module

public import ReasLib.Probability.Process.RunningSup
public import ReasLib.Probability.Process.PathRegularity
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

/-!
# A counterexample to the continuous-time Doob tail bound

A random spike on the unit interval has value one when time equals the sampled point
and zero elsewhere. Each fixed-time value is almost surely zero, so the process is a
martingale. Its running absolute supremum up to time one is almost surely one.
The terminal moment is zero, and the Doob tail bound fails for these paths, which
lack right continuity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

noncomputable section

universe u

namespace ProbabilityTheory

section Counterexample

/-- Lebesgue measure restricted to the closed unit interval. -/
private def unitIntervalVolume : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The restricted Lebesgue measure on `[0, 1]` is a probability
measure. -/
private lemma unitIntervalVolume_isProbability :
    IsProbabilityMeasure unitIntervalVolume := by
  -- Proof comment: the restricted volume of `[0, 1]` evaluates to `1` on the full space.
  refine ⟨?_⟩
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
  rw [Measure.restrict_apply₀]
  · simp [Real.volume_Icc]
  · exact MeasurableSet.univ.nullMeasurableSet

/-- The spike process has value one at the time equal to the sample point and zero elsewhere. -/
private def spikeProcess : NNReal → ℝ → ℝ :=
  fun t ↦ Set.indicator ({(t : ℝ)} : Set ℝ) (fun _ ↦ (1 : ℝ))

/-- Each time slice of the spike process is measurable. -/
private lemma spikeProcess_stronglyMeasurable (t : NNReal) :
    StronglyMeasurable (spikeProcess t) := by
  -- Proof comment: the spike slice is an indicator of a measurable singleton with constant value
  -- `1`.
  simpa [spikeProcess] using
    (stronglyMeasurable_const.indicator (MeasurableSet.singleton (t : ℝ)))

/-- Every spike slice vanishes almost everywhere under the atomless
measure on `[0, 1]`. -/
private lemma spikeProcess_ae_eq_zero (t : NNReal) :
    spikeProcess t =ᵐ[unitIntervalVolume] 0 := by
  -- Proof comment: the spike lives on a singleton, and singletons have zero restricted Lebesgue
  -- measure.
  have hsingleton : unitIntervalVolume ({(t : ℝ)} : Set ℝ) = 0 := by
    have hsubs : ({(t : ℝ)} : Set ℝ).Subsingleton := by
      intro x hx y hy
      simpa using hx.trans hy.symm
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) _ = 0
    exact hsubs.measure_zero _
  simpa [spikeProcess] using
    (indicator_meas_zero (μ := unitIntervalVolume) (f := fun _ : ℝ ↦ (1 : ℝ)) hsingleton)

/-- Each slice of the spike process is integrable because it vanishes almost everywhere. -/
private lemma spikeProcess_integrable (t : NNReal) :
    Integrable (spikeProcess t) unitIntervalVolume :=
  (integrable_zero ℝ ℝ unitIntervalVolume).congr (spikeProcess_ae_eq_zero t).symm

/-- Under the full filtration, the spike process is a martingale
because every time slice is almost surely zero. -/
private lemma spikeProcess_martingale :
    Martingale (m0 := Real.measureSpace.toMeasurableSpace) spikeProcess
      (⊤ : Filtration NNReal Real.measureSpace.toMeasurableSpace) unitIntervalVolume := by
  exact (martingale_zero ℝ (⊤ : Filtration NNReal Real.measureSpace.toMeasurableSpace)
    unitIntervalVolume).congr
    (fun t ↦ spikeProcess_stronglyMeasurable t)
    (fun t ↦ (spikeProcess_ae_eq_zero t).symm)

/-- On the support interval `[0, 1]`, the running supremum of the
spike process up to time `1` is at least `1`, hence exceeds the threshold `1 / 2`. -/
private lemma half_le_continuousRunningAbsSup_spikeProcess
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ runningAbsSup spikeProcess 1 ω := by
  -- Proof comment: the path has a unit spike exactly at time `t = ω`, which is available because
  -- `ω ∈ [0, 1]`.
  let tω : NNReal := ⟨ω, hω.1⟩
  have htω : tω ∈ Set.Icc (0 : NNReal) (1 : NNReal) := by
    refine Set.mem_Icc.mpr ⟨bot_le, ?_⟩
    exact_mod_cast hω.2
  have hvalue : spikeProcess tω ω = 1 := by
    change Set.indicator ({ω} : Set ℝ) (fun _ ↦ (1 : ℝ)) ω = 1
    exact Set.indicator_of_mem (Set.mem_singleton ω) _
  calc
    ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal |spikeProcess tω ω| := by
      rw [hvalue]
      norm_num
    _ ≤ runningAbsSup spikeProcess 1 ω := abs_le_runningAbsSup spikeProcess 1 ω htω

/-- The threshold event for the spike process contains the full support
interval `[0, 1]`. -/
private lemma unitInterval_subset_spikeEvent :
    Set.Icc (0 : ℝ) 1 ⊆ {ω | ENNReal.ofReal (1 / 2 : ℝ) ≤ runningAbsSup spikeProcess 1 ω} := by
  -- Proof comment: every point of `[0, 1]` witnesses its own spike time.
  intro ω hω
  exact half_le_continuousRunningAbsSup_spikeProcess hω

/-- The terminal `L¹` moment at time `1` vanishes for the spike
process because the terminal spike occurs on a singleton. -/
private lemma spikeProcess_terminalMoment_eq_zero :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow |spikeProcess 1 ω| (1 : ℝ)) ∂unitIntervalVolume = 0 := by
  -- Proof comment: the terminal slice is almost everywhere zero, so its `L¹` moment vanishes.
  have hzero :
      (fun ω ↦ ENNReal.ofReal (Real.rpow |spikeProcess 1 ω| (1 : ℝ))) =ᵐ[unitIntervalVolume] 0 := by
    filter_upwards [spikeProcess_ae_eq_zero (1 : NNReal)] with ω hω
    simp [hω]
  exact MeasureTheory.lintegral_eq_zero_of_ae_eq_zero hzero

/-- The spike process is not right continuous at the sample point
`ω = 0` and time `t = 0`. -/
private lemma spikeProcess_not_rightContinuous :
    ¬ HasRightContinuousPaths spikeProcess := by
  intro hrc
  have hcont := hrc 0 0
  rw [Metric.continuousWithinAt_iff] at hcont
  -- Proof comment: right continuity at `0` would force the path to stay within `1 / 2` of the
  -- value `1` on a small right-neighborhood of `0`.
  rcases hcont (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
  let x : NNReal := ⟨δ / 2, by positivity⟩
  have hx_mem : x ∈ Set.Ici (0 : NNReal) := by
    exact show (0 : NNReal) ≤ x from bot_le
  have hx_dist : dist x (0 : NNReal) < δ := by
    rw [NNReal.dist_eq]
    change |((x : NNReal) : ℝ) - 0| < δ
    rw [show ((x : NNReal) : ℝ) = δ / 2 by rfl, sub_zero,
      abs_of_nonneg (by positivity)]
    exact half_lt_self hδ_pos
  have hx_val : spikeProcess x 0 = 0 := by
    have hx_ne : ((x : NNReal) : ℝ) ≠ 0 := by
      rw [show ((x : NNReal) : ℝ) = δ / 2 by rfl]
      positivity
    simp [spikeProcess, hx_ne]
  have hzero_val : spikeProcess 0 0 = 1 := by
    simp [spikeProcess]
  have hclose : dist (spikeProcess x 0) (spikeProcess 0 0) < 1 / 2 := hδ hx_mem hx_dist
  rw [hx_val, hzero_val, Real.dist_eq] at hclose
  norm_num at hclose

end Counterexample

section LiftedCounterexample

/-- The lift of the real sample space to universe `u`. -/
private abbrev LiftedSpikeSpace : Type u := ULift.{u} ℝ

/-- The pushforward of the unit-interval probability measure along `ULift.up`. -/
private def liftedUnitIntervalVolume : Measure LiftedSpikeSpace :=
  Measure.map ULift.up unitIntervalVolume

/-- The lifted spike process is the base spike process composed with
`ULift.down`. -/
private def liftedSpikeProcess : NNReal → LiftedSpikeSpace → ℝ :=
  fun t ω ↦ spikeProcess t ω.down

/-- The lifted unit-interval measure is still a probability measure. -/
private lemma liftedUnitIntervalVolume_isProbability :
    IsProbabilityMeasure liftedUnitIntervalVolume := by
  -- Proof comment: the pushforward of a probability measure along a measurable equivalence is
  -- again a probability measure.
  refine ⟨?_⟩
  change Measure.map ULift.up unitIntervalVolume Set.univ = 1
  rw [Measure.map_apply measurable_up MeasurableSet.univ]
  exact unitIntervalVolume_isProbability.measure_univ

/-- Each lifted spike slice is strongly measurable. -/
private lemma liftedSpikeProcess_stronglyMeasurable (t : NNReal) :
    StronglyMeasurable (liftedSpikeProcess t) := by
  -- Proof comment: compose the measurable base slice with `ULift.down`.
  exact (spikeProcess_stronglyMeasurable t).comp_measurable measurable_down

/-- Every lifted spike slice is still almost everywhere zero. -/
private lemma liftedSpikeProcess_ae_eq_zero (t : NNReal) :
    liftedSpikeProcess t =ᵐ[liftedUnitIntervalVolume] 0 := by
  -- Proof comment: rewrite the pushed-forward law as a map along `ULift.up` and pull the base
  -- almost-everywhere-zero statement forward.
  rw [Filter.EventuallyEq, liftedUnitIntervalVolume, MeasureTheory.ae_map_iff
    measurable_up.aemeasurable]
  · exact spikeProcess_ae_eq_zero t
  · exact measurableSet_eq_fun (liftedSpikeProcess_stronglyMeasurable t).measurable measurable_const

/-- Each slice of the lifted spike process is integrable because it vanishes almost everywhere. -/
private lemma liftedSpikeProcess_integrable (t : NNReal) :
    Integrable (liftedSpikeProcess t) liftedUnitIntervalVolume :=
  (integrable_zero LiftedSpikeSpace ℝ liftedUnitIntervalVolume).congr (liftedSpikeProcess_ae_eq_zero t).symm

/-- The lifted spike process is a martingale for the full filtration. -/
private lemma liftedSpikeProcess_martingale :
    Martingale (m0 := inferInstance) liftedSpikeProcess
      (⊤ : Filtration NNReal (inferInstance : MeasurableSpace LiftedSpikeSpace))
      liftedUnitIntervalVolume := by
  exact (martingale_zero ℝ (⊤ : Filtration NNReal (inferInstance : MeasurableSpace LiftedSpikeSpace))
    liftedUnitIntervalVolume).congr
    (fun t ↦ liftedSpikeProcess_stronglyMeasurable t)
    (fun t ↦ (liftedSpikeProcess_ae_eq_zero t).symm)

/-- On the lifted support points `ULift.up ω` with `ω ∈ [0,1]`, the
running supremum still exceeds `1 / 2`. -/
private lemma half_le_continuousRunningAbsSup_liftedSpikeProcess
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ runningAbsSup liftedSpikeProcess 1 (ULift.up ω) := by
  -- Proof comment: evaluate the lifted process at `ULift.up ω`; it is definitionally the base
  -- spike path at `ω`.
  simpa [liftedSpikeProcess, runningAbsSup_apply] using
    half_le_continuousRunningAbsSup_spikeProcess hω

/-- The lifted half-threshold event at time `1`. -/
private def liftedSpikeHalfEvent : Set LiftedSpikeSpace :=
  {ω | ENNReal.ofReal (1 / 2 : ℝ) ≤ runningAbsSup liftedSpikeProcess 1 ω}

/-- The lifted threshold event has mass at least one. -/
private lemma liftedSpikeEvent_measure_ge_one :
    (1 : ENNReal) ≤ liftedUnitIntervalVolume liftedSpikeHalfEvent := by
  let supportSet : Set LiftedSpikeSpace := ULift.down ⁻¹' Set.Icc (0 : ℝ) 1
  have hsupport_subset : supportSet ⊆ liftedSpikeHalfEvent := by
    intro ω hω
    exact half_le_continuousRunningAbsSup_liftedSpikeProcess (ω := ω.down) hω
  have hsupport_meas : MeasurableSet supportSet := by
    exact measurable_down measurableSet_Icc
  have hsupport_measure : liftedUnitIntervalVolume supportSet = 1 := by
    rw [liftedUnitIntervalVolume, Measure.map_apply measurable_up hsupport_meas]
    change unitIntervalVolume (Set.Icc (0 : ℝ) 1) = 1
    rw [unitIntervalVolume, Measure.restrict_apply₀]
    · simp [Real.volume_Icc]
    · exact measurableSet_Icc.nullMeasurableSet
  calc
    (1 : ENNReal) = liftedUnitIntervalVolume supportSet := hsupport_measure.symm
    _ ≤ liftedUnitIntervalVolume liftedSpikeHalfEvent := measure_mono hsupport_subset

/-- The lifted terminal `L¹` moment still vanishes. -/
private lemma liftedSpikeProcess_terminalMoment_eq_zero :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow |liftedSpikeProcess 1 ω| (1 : ℝ))
      ∂liftedUnitIntervalVolume = 0 := by
  -- Proof comment: the lifted terminal slice is still almost everywhere zero, so its `L¹`
  -- moment vanishes exactly as in the base-space argument.
  have hzero :
      (fun ω ↦ ENNReal.ofReal (Real.rpow |liftedSpikeProcess 1 ω| (1 : ℝ))) =ᵐ[
        liftedUnitIntervalVolume] 0 := by
    filter_upwards [liftedSpikeProcess_ae_eq_zero (1 : NNReal)] with ω hω
    simp [hω]
  exact MeasureTheory.lintegral_eq_zero_of_ae_eq_zero hzero

/-- Lifting the sample space does not repair the failure of right
continuity. -/
private lemma liftedSpikeProcess_not_rightContinuous :
    ¬ HasRightContinuousPaths liftedSpikeProcess := by
  -- Proof comment: a right-continuity witness on the lifted space would restrict along `ULift.up`
  -- to a right-continuity witness for the original spike process.
  intro hrc
  apply spikeProcess_not_rightContinuous
  intro ω t
  simpa [liftedSpikeProcess] using hrc (ULift.up ω) t

/-- The lifted spike process violates the `L¹` tail bound with
`threshold = 1 / 2` and `T = 1`. -/
private lemma liftedSpikeProcess_fails_tail_bound :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow |liftedSpikeProcess 1 ω| (1 : ℝ))
      ∂liftedUnitIntervalVolume <
      ENNReal.ofReal (Real.rpow (1 / 2 : ℝ) (1 : ℝ)) *
        liftedUnitIntervalVolume liftedSpikeHalfEvent := by
  -- Proof comment: the left-hand side is zero, while the right-hand side is bounded below by the
  -- positive constant `(1 / 2)^1` because the event has mass at least `1`.
  rw [liftedSpikeProcess_terminalMoment_eq_zero]
  have hhalf_pos : 0 < ENNReal.ofReal (Real.rpow (1 / 2 : ℝ) (1 : ℝ)) := by
    norm_num
  have hhalf_le :
      ENNReal.ofReal (Real.rpow (1 / 2 : ℝ) (1 : ℝ)) ≤
        ENNReal.ofReal (Real.rpow (1 / 2 : ℝ) (1 : ℝ)) *
          liftedUnitIntervalVolume liftedSpikeHalfEvent := by
    simpa using
      (mul_le_mul_left' liftedSpikeEvent_measure_ge_one
        (ENNReal.ofReal (Real.rpow (1 / 2 : ℝ) (1 : ℝ))))
  exact lt_of_lt_of_le hhalf_pos hhalf_le

end LiftedCounterexample
/-- There is a martingale or nonnegative submartingale on a probability space without
right-continuous paths for which the Doob `L^p` tail bound for the running absolute supremum
fails. -/
public theorem exists_doob_tail_counterexample :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (μ : Measure Ω') (ℱ : Filtration NNReal mΩ')
      (X : NNReal → Ω' → ℝ) (T : NNReal) (p threshold : ℝ),
      IsProbabilityMeasure μ ∧
        (Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) ∧
        ¬ HasRightContinuousPaths X ∧
        1 ≤ p ∧
        0 < threshold ∧
        ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ <
          ENNReal.ofReal (Real.rpow threshold p) *
            μ {ω | ENNReal.ofReal threshold ≤ runningAbsSup X T ω} := by
  -- Proof comment: use the spike process on `ULift ℝ` with the pushed-forward unit-interval
  -- measure; the lifted helper package already records the martingale property, the failure of
  -- right continuity, and the explicit violation of the tail bound.
  refine ⟨LiftedSpikeSpace, inferInstance, liftedUnitIntervalVolume,
    (⊤ : Filtration NNReal (inferInstance : MeasurableSpace LiftedSpikeSpace)),
    liftedSpikeProcess, (1 : NNReal), (1 : ℝ), (1 / 2 : ℝ), ?_⟩
  refine ⟨liftedUnitIntervalVolume_isProbability, Or.inl liftedSpikeProcess_martingale,
    liftedSpikeProcess_not_rightContinuous, by norm_num, by norm_num, ?_⟩
  simpa [liftedSpikeHalfEvent] using liftedSpikeProcess_fails_tail_bound

end ProbabilityTheory
