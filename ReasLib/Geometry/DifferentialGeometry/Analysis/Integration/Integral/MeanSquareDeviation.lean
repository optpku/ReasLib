/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.L2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem integral_norm_sub_average_sq_le_integral_norm_sub_sq
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : X → F} (hf : MemLp f 2 μ) (c : F) :
    (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  exact hf.integral_norm_sub_average_sq_le c

theorem integral_norm_sub_const_sq_le_two_difference_add
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : F) :
    (∫ x, ‖f x - c‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * ∫ x, ‖g x - c‖ ^ 2 ∂μ := by
  exact hf.integral_norm_sub_sq_le_two_difference_add hg c

end DifferentialGeometry.Analysis

end

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem monotoneOn_integral_norm_sub_average_sq_ball
    {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : X → F} {c : X} {R : ℝ}
    [IsFiniteMeasure (μ.restrict (Metric.ball c R))]
    (hf : MemLp f 2 (μ.restrict (Metric.ball c R))) :
    MonotoneOn (fun r => ∫ x in Metric.ball c r,
      ‖f x - ⨍ y in Metric.ball c r, f y ∂μ‖ ^ 2 ∂μ) (Set.Ioc (0 : ℝ) R) := by
  intro r hr s hs hrs
  have hrR : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball hr.2
  have hsR : Metric.ball c s ⊆ Metric.ball c R := Metric.ball_subset_ball hs.2
  have hrs' : Metric.ball c r ⊆ Metric.ball c s := Metric.ball_subset_ball hrs
  let : IsFiniteMeasure (μ.restrict (Metric.ball c s)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono hsR).trans_lt
        (by simpa using measure_lt_top (μ.restrict (Metric.ball c R)) Set.univ)).ne
  let : IsFiniteMeasure (μ.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono hrR).trans_lt
        (by simpa using measure_lt_top (μ.restrict (Metric.ball c R)) Set.univ)).ne
  have hfr := hf.mono_measure (Measure.restrict_mono_set μ hrR)
  have hfs := hf.mono_measure (Measure.restrict_mono_set μ hsR)
  let m := ⨍ y in Metric.ball c s, f y ∂μ
  apply (integral_norm_sub_average_sq_le_integral_norm_sub_sq hfr m).trans
  exact setIntegral_mono_set (hfs.sub (memLp_const m)).norm.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall hrs')


end DifferentialGeometry.Analysis

end

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem integral_component_sub_average_sq_le_vector_variance
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → EuclideanSpace ℝ ι} (hf : MemLp f 2 μ) (i : ι) :
    (∫ x, (f x i - ⨍ y, f y i ∂μ) ^ 2 ∂μ) ≤
      ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ := by
  let m := ⨍ y, f y ∂μ
  have hfi : MemLp (fun x => f x i) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp_memLp' hf
  have hh := integral_norm_sub_average_sq_le_integral_norm_sub_sq hfi (m i)
  simp only [Real.norm_eq_abs, sq_abs] at hh
  apply hh.trans
  apply integral_mono_ae (hfi.sub (memLp_const (m i))).integrable_sq
    (hf.sub (memLp_const m)).norm.integrable_sq
  filter_upwards with x
  change (f x i - m i) ^ 2 ≤ ‖f x - m‖ ^ 2
  have hp := PiLp.norm_apply_le (f x - m) i
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) hp 2

end DifferentialGeometry.Analysis

end
