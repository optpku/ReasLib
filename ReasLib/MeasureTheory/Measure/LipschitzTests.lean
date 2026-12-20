/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Regular
public import ReasLib.MeasureTheory.Measure.SeparatingFamily
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Lipschitz tests for Radon measures

On a metric Borel space, Radon measures are determined by their common
integrals against `[0, 1]`-valued functions with Lipschitz constant at
most one. On a locally compact metric Borel space, compactly supported
tests from the same class suffice.

Scaled thickened indicators provide the test functions used to recover
the masses of compact sets.
-/

@[expose] public section

namespace LipschitzTests

universe u

open MeasureTheory Measure Filter Set
open scoped Topology CompactlySupported

variable {E : Type u}

/-- The family `Lip₁(E; [0,1])` of `[0,1]`-valued real functions on `E` with Lipschitz constant
at most `1`. -/
@[reducible] def unitInterval (E : Type u) [MetricSpace E] : Set (E → ℝ) :=
  {f | LipschitzWith 1 f ∧ MapsTo f univ (Set.Icc (0 : ℝ) 1)}

/-- The family `C_c(E) ∩ Lip₁(E; [0,1])` of bundled compactly supported tests. -/
@[reducible] def compactlySupported (E : Type u) [MetricSpace E] : Set (C_c(E, ℝ)) :=
  ((↑) : C_c(E, ℝ) → E → ℝ) ⁻¹' unitInterval E

/-- For `0 < ε ≤ 1`, scaling the thickened indicator of `K` by `ε` produces a test
function in `Lip₁(E; [0,1])`. -/
lemma scaledCutoff_mem [MetricSpace E]
    {K : Set E} {ε : ℝ} (hε : 0 < ε) (hε_le_one : ε ≤ 1) :
    (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) ∈
      unitInterval E := by
  refine ⟨?_, ?_⟩
  · have hε_toNNReal_pos : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
    have hbase :
        LipschitzWith ε.toNNReal⁻¹ (fun x : E ↦ (thickenedIndicator hε K x : ℝ)) := by
      change LipschitzWith ε.toNNReal⁻¹ (NNReal.toReal ∘ ⇑(thickenedIndicator hε K))
      simpa only [one_mul] using
        (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hε K))
    have hsmul : LipschitzWith ‖ε‖₊ (fun r : ℝ ↦ ε * r) := by
      simpa using (lipschitzWith_smul (α := ℝ) (β := ℝ) ε)
    have hcomp :
        LipschitzWith (‖ε‖₊ * ε.toNNReal⁻¹)
          (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) := by
      exact hsmul.comp hbase
    have hconst : ‖ε‖₊ * ε.toNNReal⁻¹ = 1 := by
      rw [← Real.toNNReal_eq_nnnorm_of_nonneg hε.le]
      exact mul_inv_cancel₀ hε_toNNReal_pos.ne'
    -- Scaling by `ε` cancels the `ε⁻¹` Lipschitz constant of the cutoff.
    simpa [hconst] using hcomp
  · intro x _
    change
      0 ≤ ε * (thickenedIndicator hε K x : ℝ) ∧
        ε * (thickenedIndicator hε K x : ℝ) ≤ 1
    constructor
    · positivity
    · -- The thickened indicator is bounded by `1`, so the extra factor `ε ≤ 1` preserves the
      -- unit-interval range.
      have hx_le_one : (thickenedIndicator hε K x : ℝ) ≤ (1 : ℝ) := by
        have hNN := thickenedIndicator_le_one hε K x
        exact_mod_cast hNN
      have hmul_le : ε * (thickenedIndicator hε K x : ℝ) ≤ ε * 1 := by
        exact mul_le_mul_of_nonneg_left hx_le_one hε.le
      have hε_mul_one_le_one : ε * (1 : ℝ) ≤ 1 := by
        simpa using hε_le_one
      exact hmul_le.trans hε_mul_one_le_one

/-- The real-valued scaled thickened indicator vanishes outside the
`ε`-thickening. -/
private lemma scaledCutoff_eq_zero [MetricSpace E]
    {K : Set E} {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∉ Metric.thickening ε K) :
    ε * (thickenedIndicator hε K x : ℝ) = 0 := by
  -- Outside the thickening the cutoff itself is zero, so the scaled version is also zero.
  simp [thickenedIndicator_zero hε K hx]

/-- If the `ε`-thickening of `K` stays inside `V` and `closure V` is
compact, then the scaled thickened indicator defines an element of `C_c(E, ℝ)`. -/
lemma exists_compactlySupportedCutoff [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {K V : Set E} {ε : ℝ} (hε : 0 < ε)
    (hthick : Metric.thickening ε K ⊆ V) (hVc : IsCompact (closure V)) :
    ∃ g : C_c(E, ℝ), (g : E → ℝ) = fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ) := by
  have hContinuousScaledThickenedIndicator :
      Continuous (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) := by
    -- The cutoff is continuous as a scalar multiple of the bundled continuous indicator.
    exact continuous_const.mul (NNReal.continuous_coe.comp (thickenedIndicator hε K).continuous)
  let f : C(E, ℝ) :=
    ⟨fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ), hContinuousScaledThickenedIndicator⟩
  have hsupport :
      Function.support (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) ⊆ closure V := by
    -- Outside `V` the thickened indicator vanishes because its whole thickening stays in `V`.
    refine Function.support_subset_iff'.2 ?_
    intro x hxV
    have hxV' : x ∉ V := fun hx => hxV (subset_closure hx)
    have hx_not_thick : x ∉ Metric.thickening ε K := by
      intro hx_thick
      exact hxV' (hthick hx_thick)
    -- The support condition is pointwise: outside `closure V` the scaled cutoff is zero.
    exact scaledCutoff_eq_zero (K := K) hε hx_not_thick
  -- The support is contained in the compact set `closure V`, so the continuous map is compactly
  -- supported.
  refine ⟨⟨f, HasCompactSupport.of_support_subset_isCompact hVc hsupport⟩, rfl⟩

/-- A real-valued function that vanishes off `U` is integrable once its
restriction to `U` is integrable. -/
private lemma integrable_of_zero_off [MeasurableSpace E] {μ : Measure E}
    {U : Set E} (_hU_meas : MeasurableSet U) {f : E → ℝ} (hzero : ∀ x ∉ U, f x = 0)
    (hf : Integrable f (μ.restrict U)) :
    Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 hzero)).mp hf

/-- A real-valued function that vanishes off `U` has the same integral
against `μ` and `μ.restrict U`. -/
private lemma integral_eq_restrict_of_zero_off [MeasurableSpace E] {μ : Measure E}
    {U : Set E} (_hU_meas : MeasurableSet U) {f : E → ℝ} (hzero : ∀ x ∉ U, f x = 0) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ.restrict U) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

/-- If two measures agree on all common integrals over
`Lip₁(E; [0,1])`, then their restricted integrals of a thickened indicator agree on any measurable
set containing the corresponding thickening, provided the restrictions are finite. -/
private lemma cutoffIntegral_eq_of_tests
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {μ ν : Measure E} {K U : Set E} {ε : ℝ}
    [IsFiniteMeasure (μ.restrict U)] [IsFiniteMeasure (ν.restrict U)]
    (hInt :
      ∀ ⦃f : E → ℝ⦄, f ∈ unitInterval E →
        Integrable f μ → Integrable f ν → ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (hU_meas : MeasurableSet U) (hε : 0 < ε) (hε_le_one : ε ≤ 1)
    (hthick : Metric.thickening ε K ⊆ U) :
    ∫ x, (thickenedIndicator hε K x : ℝ) ∂(μ.restrict U) =
      ∫ x, (thickenedIndicator hε K x : ℝ) ∂(ν.restrict U) := by
  have htest :
      (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) ∈
        unitInterval E :=
    scaledCutoff_mem (K := K) hε hε_le_one
  have hzero_off_U : ∀ x ∉ U, ε * (thickenedIndicator hε K x : ℝ) = 0 := by
    intro x hxU
    exact scaledCutoff_eq_zero (K := K) hε fun hx_thick ↦
      hxU (hthick hx_thick)
  have hscaled_int_μ : Integrable (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) μ := by
    have hscaled_restrict : Integrable (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ))
        (μ.restrict U) := by
      -- On the finite restriction, integrability follows directly from the standard cutoff lemma.
      exact (integrable_thickenedIndicator K hε).const_mul ε
    exact integrable_of_zero_off (μ := μ) hU_meas hzero_off_U
      hscaled_restrict
  have hscaled_int_ν : Integrable (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ)) ν := by
    have hscaled_restrict : Integrable (fun x : E ↦ ε * (thickenedIndicator hε K x : ℝ))
        (ν.restrict U) := by
      exact (integrable_thickenedIndicator K hε).const_mul ε
    exact integrable_of_zero_off (μ := ν) hU_meas hzero_off_U
      hscaled_restrict
  have hEq_scaled :
      ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂μ =
        ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂ν :=
    hInt htest hscaled_int_μ hscaled_int_ν
  have hEq_scaled_restrict :
      ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(μ.restrict U) =
        ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(ν.restrict U) := by
    -- Rewrite both full integrals through restriction because the cutoff vanishes off `U`.
    calc
      ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(μ.restrict U)
          = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂μ := by
              symm
              exact integral_eq_restrict_of_zero_off (μ := μ) hU_meas hzero_off_U
      _ = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂ν := hEq_scaled
      _ = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(ν.restrict U) := by
              exact integral_eq_restrict_of_zero_off (μ := ν) hU_meas hzero_off_U
  -- Divide out the positive scalar `ε` to recover equality for the unscaled cutoff.
  have hcancel := congrArg (fun t : ℝ => ε⁻¹ * t) hEq_scaled_restrict
  simpa [integral_const_mul, mul_assoc, hε.ne'] using hcancel

/-- A compactly supported scaled thickened indicator yields the same
restricted integrals for `μ` and `ν` once the two measures agree on all compactly supported
`[0,1]`-valued `1`-Lipschitz tests. -/
private lemma cutoffIntegral_eq_of_compactTests
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] {K V : Set E} {ε : ℝ}
    (hInt :
      ∀ ⦃f : E → ℝ⦄,
        f ∈ (((↑) : C_c(E, ℝ) → E → ℝ) ''
            compactlySupported E) →
        Integrable f μ → Integrable f ν → ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (hV_meas : MeasurableSet V) (hVc : IsCompact (closure V)) (hε : 0 < ε) (hε_le_one : ε ≤ 1)
    (hthick : Metric.thickening ε K ⊆ V) :
    ∫ x, (thickenedIndicator hε K x : ℝ) ∂(μ.restrict V) =
      ∫ x, (thickenedIndicator hε K x : ℝ) ∂(ν.restrict V) := by
  obtain ⟨g, hg_def⟩ :=
    exists_compactlySupportedCutoff (K := K) (V := V) hε hthick hVc
  have hg_mem :
      (g : E → ℝ) ∈ (((↑) : C_c(E, ℝ) → E → ℝ) ''
        compactlySupported E) := by
    refine ⟨g, ?_, rfl⟩
    change (g : E → ℝ) ∈ unitInterval E
    rw [hg_def]
    exact scaledCutoff_mem hε hε_le_one
  have hg_int_μ : Integrable (g : E → ℝ) μ := by
    -- Compact support makes the test integrable against any locally finite measure.
    exact g.integrable
  have hg_int_ν : Integrable (g : E → ℝ) ν := by
    exact g.integrable
  have hEq_scaled : ∫ x, (g : E → ℝ) x ∂μ = ∫ x, (g : E → ℝ) x ∂ν := by
    exact hInt hg_mem hg_int_μ hg_int_ν
  have hzero_off_V : ∀ x ∉ V, ε * (thickenedIndicator hε K x : ℝ) = 0 := by
    intro x hxV
    exact scaledCutoff_eq_zero (K := K) hε fun hx_thick ↦
      hxV (hthick hx_thick)
  have hEq_scaled_restrict :
      ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(μ.restrict V) =
        ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(ν.restrict V) := by
    -- Rewrite both full integrals through restriction because the cutoff vanishes off `V`.
    calc
      ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(μ.restrict V)
          = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂μ := by
              symm
              exact integral_eq_restrict_of_zero_off (μ := μ) hV_meas hzero_off_V
      _ = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂ν := by simpa [hg_def] using hEq_scaled
      _ = ∫ x, ε * (thickenedIndicator hε K x : ℝ) ∂(ν.restrict V) := by
              exact integral_eq_restrict_of_zero_off (μ := ν) hV_meas hzero_off_V
  -- Divide out the positive scalar `ε` to recover equality for the unscaled cutoff.
  have hcancel := congrArg (fun t : ℝ => ε⁻¹ * t) hEq_scaled_restrict
  simpa [integral_const_mul, mul_assoc, hε.ne'] using hcancel

/-- Equality of restricted integrals of thickened indicators along a
shrinking sequence forces equality on the underlying compact set. -/
private lemma compact_eq_of_cutoff_limit
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {μ ν : Measure E} {K U : Set E}
    [IsFiniteMeasure (μ.restrict U)] [IsFiniteMeasure (ν.restrict U)]
    (hK : IsCompact K) (hU_meas : MeasurableSet U) (hKU : K ⊆ U) {δs : ℕ → ℝ}
    (hδs_pos : ∀ n, 0 < δs n) (hδs_tendsto : Filter.Tendsto δs atTop (𝓝 0))
    (hEq_restrict :
      ∀ n,
        ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(μ.restrict U) =
          ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(ν.restrict U)) :
    μ K = ν K := by
  have hμK_restrict_lt : (μ.restrict U) K < ⊤ := measure_lt_top (μ := μ.restrict U) K
  have hνK_restrict_lt : (ν.restrict U) K < ⊤ := measure_lt_top (μ := ν.restrict U) K
  have hμK_lt : μ K < ⊤ := by
    simpa [Measure.restrict_apply' hU_meas, inter_eq_left.mpr hKU] using hμK_restrict_lt
  have hνK_lt : ν K < ⊤ := by
    simpa [Measure.restrict_apply' hU_meas, inter_eq_left.mpr hKU] using hνK_restrict_lt
  have hμ_tendsto :
      Filter.Tendsto (fun n ↦ ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(μ.restrict U))
        atTop (𝓝 ((μ.restrict U).real K)) := by
    simpa using
      tendsto_integral_thickenedIndicator_of_isClosed (μ := μ.restrict U) hK.isClosed
        hδs_pos hδs_tendsto
  have hν_tendsto :
      Filter.Tendsto (fun n ↦ ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(ν.restrict U))
        atTop (𝓝 ((ν.restrict U).real K)) := by
    simpa using
      tendsto_integral_thickenedIndicator_of_isClosed (μ := ν.restrict U) hK.isClosed
        hδs_pos hδs_tendsto
  have hμ_tendsto' :
      Filter.Tendsto (fun n ↦ ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(ν.restrict U))
        atTop (𝓝 ((μ.restrict U).real K)) := by
    refine hμ_tendsto.congr' ?_
    filter_upwards [Filter.Eventually.of_forall hEq_restrict] with n hn
    exact hn
  have hreal_restrict : (μ.restrict U).real K = (ν.restrict U).real K :=
    tendsto_nhds_unique hμ_tendsto' hν_tendsto
  have hμ_real : (μ.restrict U).real K = μ.real K := by
    simpa [inter_eq_left.mpr hKU] using
      (measureReal_restrict_apply' (μ := μ) (s := U) (t := K) hU_meas)
  have hν_real : (ν.restrict U).real K = ν.real K := by
    simpa [inter_eq_left.mpr hKU] using
      (measureReal_restrict_apply' (μ := ν) (s := U) (t := K) hU_meas)
  have hreal : μ.real K = ν.real K := by
    simpa [hμ_real, hν_real] using hreal_restrict
  exact (measureReal_eq_measureReal_iff (μ := μ) (ν := ν) (s := K) (t := K) hμK_lt.ne hνK_lt.ne).mp
    hreal

/-- If two Radon measures agree on all common integrals over
`Lip₁(E; [0,1])`, then they agree on compact sets. -/
private lemma compact_eq_of_tests
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {μ ν : Measure E}
    (hμ : IsRadonMeasure μ) (hν : IsRadonMeasure ν)
    (hInt :
      ∀ ⦃f : E → ℝ⦄, f ∈ unitInterval E →
        Integrable f μ → Integrable f ν → ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    {K : Set E} (hK : IsCompact K) :
    μ K = ν K := by
  obtain ⟨Uμ, hKUμ, hUμ_open, hμUμ⟩ :=
    @IsCompact.exists_open_superset_measure_lt_top E _ _ K hK μ hμ.locallyFinite
  obtain ⟨Uν, hKUν, hUν_open, hνUν⟩ :=
    @IsCompact.exists_open_superset_measure_lt_top E _ _ K hK ν hν.locallyFinite
  let U : Set E := Uμ ∩ Uν
  have hKU : K ⊆ U := fun x hx ↦ ⟨hKUμ hx, hKUν hx⟩
  have hU_open : IsOpen U := hUμ_open.inter hUν_open
  have hμU : μ U < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hμUμ
  have hνU : ν U < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) hνUν
  obtain ⟨δ, hδ_pos, hδU⟩ := hK.exists_thickening_subset_open hU_open hKU
  let δ0 : ℝ := min δ 1
  have hδ0_pos : 0 < δ0 := lt_min hδ_pos zero_lt_one
  have hδ0_le_δ : δ0 ≤ δ := min_le_left _ _
  have hδ0_le_one : δ0 ≤ 1 := min_le_right _ _
  let δs : ℕ → ℝ := fun n ↦ δ0 / (n + 1)
  have hδs_pos : ∀ n, 0 < δs n := by
    intro n
    exact div_pos hδ0_pos (Nat.cast_add_one_pos n)
  have hδs_le_δ : ∀ n, δs n ≤ δ := by
    intro n
    calc
      δs n = δ0 / (n + 1) := rfl
      _ ≤ δ0 := div_le_self hδ0_pos.le (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      _ ≤ δ := hδ0_le_δ
  have hδs_le_one : ∀ n, δs n ≤ 1 := by
    intro n
    calc
      δs n = δ0 / (n + 1) := rfl
      _ ≤ δ0 := div_le_self hδ0_pos.le (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      _ ≤ 1 := hδ0_le_one
  have hδs_tendsto : Filter.Tendsto δs atTop (𝓝 0) := by
    simpa [δs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ δ0) atTop (𝓝 δ0)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat : Filter.Tendsto
          (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          atTop (𝓝 (0 : ℝ)))
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hfinμ : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.2 hμU.ne
  have hfinν : IsFiniteMeasure (ν.restrict U) :=
    isFiniteMeasure_restrict.2 hνU.ne
  have hEq_restrict :
      ∀ n,
        ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(μ.restrict U) =
          ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(ν.restrict U) := by
    intro n
    have hthickU : Metric.thickening (δs n) K ⊆ U := by
      intro x hx
      exact hδU <| Metric.thickening_mono (hδs_le_δ n) K hx
    simpa using
      @cutoffIntegral_eq_of_tests E _ _ _ μ ν K U (δs n) hfinμ hfinν
        hInt hU_meas (hδs_pos n) (hδs_le_one n) hthickU
  exact @compact_eq_of_cutoff_limit E _ _ _ μ ν K U hfinμ hfinν
    hK hU_meas hKU δs hδs_pos hδs_tendsto hEq_restrict

/-- In the locally compact case, agreement on all common integrals over
`C_c(E) ∩ Lip₁(E; [0,1])` forces agreement on compact sets. -/
private lemma compact_eq_of_compactTests
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [LocallyCompactSpace E]
    {μ ν : Measure E} (hμ : IsRadonMeasure μ) (hν : IsRadonMeasure ν)
    (hInt :
      ∀ ⦃f : E → ℝ⦄,
        f ∈ (((↑) : C_c(E, ℝ) → E → ℝ) ''
            compactlySupported E) →
        Integrable f μ → Integrable f ν → ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    {K : Set E} (hK : IsCompact K) :
    μ K = ν K := by
  obtain ⟨V, hV_open, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨δ, hδ_pos, hδV⟩ := hK.exists_thickening_subset_open hV_open hKV
  let δ0 : ℝ := min δ 1
  have hδ0_pos : 0 < δ0 := lt_min hδ_pos zero_lt_one
  have hδ0_le_δ : δ0 ≤ δ := min_le_left _ _
  have hδ0_le_one : δ0 ≤ 1 := min_le_right _ _
  let δs : ℕ → ℝ := fun n ↦ δ0 / (n + 1)
  have hδs_pos : ∀ n, 0 < δs n := by
    intro n
    exact div_pos hδ0_pos (Nat.cast_add_one_pos n)
  have hδs_le_δ : ∀ n, δs n ≤ δ := by
    intro n
    calc
      δs n = δ0 / (n + 1) := rfl
      _ ≤ δ0 := div_le_self hδ0_pos.le (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      _ ≤ δ := hδ0_le_δ
  have hδs_le_one : ∀ n, δs n ≤ 1 := by
    intro n
    calc
      δs n = δ0 / (n + 1) := rfl
      _ ≤ δ0 := div_le_self hδ0_pos.le (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      _ ≤ 1 := hδ0_le_one
  have hδs_tendsto : Filter.Tendsto δs atTop (𝓝 0) := by
    simpa [δs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ δ0) atTop (𝓝 δ0)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat : Filter.Tendsto
          (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          atTop (𝓝 (0 : ℝ)))
  have hcompμ := @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure E _ _ μ hμ.locallyFinite
  have hμV : μ V < ⊤ := lt_of_le_of_lt (measure_mono subset_closure)
    (@IsCompact.measure_lt_top E _ _ μ hcompμ (closure V) hVc)
  have hcompν := @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure E _ _ ν hν.locallyFinite
  have hνV : ν V < ⊤ := lt_of_le_of_lt (measure_mono subset_closure)
    (@IsCompact.measure_lt_top E _ _ ν hcompν (closure V) hVc)
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hfinμ : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.2 hμV.ne
  have hfinν : IsFiniteMeasure (ν.restrict V) :=
    isFiniteMeasure_restrict.2 hνV.ne
  have hEq_restrict :
      ∀ n,
        ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(μ.restrict V) =
          ∫ x, (thickenedIndicator (hδs_pos n) K x : ℝ) ∂(ν.restrict V) := by
    intro n
    have hthickV : Metric.thickening (δs n) K ⊆ V := by
      intro x hx
      exact hδV <| Metric.thickening_mono (hδs_le_δ n) K hx
    simpa using
      @cutoffIntegral_eq_of_compactTests E _ _ _ μ ν hμ.locallyFinite hν.locallyFinite
        K V (δs n) hInt hV_meas hVc (hδs_pos n) (hδs_le_one n) hthickV
  exact @compact_eq_of_cutoff_limit E _ _ _ μ ν K V hfinμ hfinν
    hK hV_meas hKV δs hδs_pos hδs_tendsto hEq_restrict

/-- On a metric Borel space, the family `Lip₁(E; [0,1])` is separating for the Radon measures. -/
theorem isSeparatingFamilyFor_radon
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] :
    IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
      (unitInterval E) := by
  unfold IsSeparatingFamilyFor
  constructor
  · -- Every `1`-Lipschitz real-valued test is continuous, hence measurable.
    intro f hf
    change LipschitzWith 1 f ∧ MapsTo f univ (Set.Icc (0 : ℝ) 1) at hf
    exact hf.1.continuous.measurable
  · intro μ ν hμ hν hInt
    change IsRadonMeasure μ at hμ
    change IsRadonMeasure ν at hν
    exact @Measure.ext_of_isCompact E _ _ _ μ ν hμ.innerRegular hν.innerRegular
      (fun _ hK ↦ compact_eq_of_tests hμ hν hInt hK)

/-- On a locally compact metric Borel space, `C_c(E) ∩ Lip₁(E; [0,1])` is separating
for the Radon measures `𝓜(E)`. -/
theorem isSeparatingFamilyFor_radon_compact
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [LocallyCompactSpace E] :
    IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
      (((↑) : C_c(E, ℝ) → E → ℝ) '' compactlySupported E) := by
  unfold IsSeparatingFamilyFor
  constructor
  · -- The underlying function of a compactly supported continuous map is measurable.
    rintro f ⟨g, -, rfl⟩
    exact g.continuous.measurable
  · intro μ ν hμ hν hInt
    change IsRadonMeasure μ at hμ
    change IsRadonMeasure ν at hν
    exact @Measure.ext_of_isCompact E _ _ _ μ ν hμ.innerRegular hν.innerRegular
      (fun _ hK ↦ compact_eq_of_compactTests hμ hν hInt hK)

end LipschitzTests
