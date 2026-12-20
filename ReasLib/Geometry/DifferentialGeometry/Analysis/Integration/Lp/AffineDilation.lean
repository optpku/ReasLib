/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Affine
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Affine
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem map_affine_le_volume_of_one_le (b : E) {r : ℝ} (hr : 1 ≤ r) :
    (volume : Measure E).map (fun x => b + r • x) ≤ volume := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Measure.map_add_smul_addHaar volume b hr0.ne']
  have hcoef : ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  calc
    _ ≤ (1 : ℝ≥0∞) • (volume : Measure E) := by gcongr
    _ = _ := one_smul _ _

theorem eLpNorm_comp_add_smul_le_of_one_le
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : E → F}
    (hf : MemLp f p volume) (b : E) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun x => f (b + r • x)) p volume ≤ eLpNorm f p volume := by
  have hm := map_affine_le_volume_of_one_le b hr
  have hfm := hf.mono_measure hm
  change eLpNorm (f ∘ fun x => b + r • x) p volume ≤ _
  rw [← eLpNorm_map_measure hfm.aestronglyMeasurable
    ((measurable_const_add b).comp (measurable_const_smul r)).aemeasurable]
  exact eLpNorm_mono_measure f hm

@[deprecated_arg hrn _hrn (since := "2026-12-15")]
theorem tendsto_eLpNorm_comp_add_smul_sub_on_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : MemLp f 2 volume) (c : E) (R : ℝ)
    {rn : ℕ → ℝ} (_hrn : ∀ n, 1 ≤ rn n) (hrlim : Tendsto rn atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => f ((1 - rn n) • c + rn n • x) - f x) 2
      (volume.restrict (Metric.ball c R))) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (1 - rn n) • c) atTop (𝓝 (0 : E)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hrlim).smul_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf.tendsto_eLpNorm_comp_add_smul_sub (by norm_num) (by simp) hb hrlim)
    (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

end MeasureTheory

end

end
