/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.Affine
public import ReasLib.MeasureTheory.Function.LpConvergence
public import ReasLib.MeasureTheory.Function.LpSeminorm.Approximation
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import ReasLib.Topology.Compactness.Parameter
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith

/-! # Strong continuity of translations and dilations

The substitution x ↦ b + r • x acts continuously at (0, 1) on every
finite Lᵖ space for an additive Haar measure. Both parameters may vary.
-/

public section

open Filter Set Metric
open scoped ENNReal Topology

theorem MeasureTheory.TendstoInLp.comp_add_smul
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] {μ : Measure V} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set V} {u : ℕ → V → F} {f : V → F}
    (h : TendstoInLp p (μ.restrict Ω) u f) (b : V) {r : ℝ} (hr : r ≠ 0) :
    TendstoInLp p (μ.restrict ((fun x => b + r • x) ⁻¹' Ω))
      (fun n x => u n (b + r • x)) (fun x => f (b + r • x)) :=
  h.comp_of_map_le_smul ((measurable_const_add b).comp (measurable_const_smul r)).aemeasurable
    ENNReal.ofReal_ne_top (μ.map_add_smul_restrict_addHaar b hr Ω).le

namespace MeasureTheory

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {f : E → F} {l : Filter ι} {b : ι → E} {r : ι → ℝ}

theorem Measure.eLpNorm_comp_add_smul_univ (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) (b : E) {r : ℝ} (hr : r ≠ 0) (f : E → F) :
    eLpNorm (fun x => f (b + r • x)) p μ =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| ^ (1 / p).toReal * eLpNorm f p μ := by
  simpa only [preimage_univ, Measure.restrict_univ] using μ.eLpNorm_comp_add_smul p b hr univ f

theorem eLpNorm_sub_translate (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
    (f : E → F) (h : E) : eLpNorm (fun x => f (x - h)) p μ = eLpNorm f p μ := by
  simpa [sub_eq_add_neg, add_comm] using μ.eLpNorm_comp_add_smul_univ p (-h) one_ne_zero f

variable [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem tendsto_comp_of_compact (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : Tendsto b l (𝓝 0)) (hr : Tendsto r l (𝓝 1)) :
    Tendsto (fun i => eLpNorm ((fun x => f (b i + r i • x)) - f) p μ) l (𝓝 0) := by
  obtain ⟨R, hR, hsub⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  let K := closedBall (0 : E) (2 * (R + 1))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu : TendstoUniformlyOn (fun i x => f (b i + r i • x)) f l K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    refine (hb.prodMk_nhds hr).eventually (hK.eventually_forall_mem
      (fun q : E × ℝ => fun x => dist (f x) (f (q.1 + q.2 • x))) (Iio ε) ?_ ?_)
    · intro x _
      exact gt_mem_nhds (by simpa)
    · unfold Function.uncurry
      fun_prop
  apply hu.tendsto_eLpNorm_sub hK.measurableSet hK.measure_ne_top
  · exact Eventually.of_forall fun i => (show Continuous ((fun x => f (b i + r i • x)) - f)
      by fun_prop).aestronglyMeasurable
  · filter_upwards [hb.norm.eventually (gt_mem_nhds (by simp : ‖(0 : E)‖ < 1)),
      hr.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with i hi hj x hx
    have hx' : 2 * (R + 1) < ‖x‖ := by simpa [K, mem_closedBall] using hx
    have hnorm := norm_sub_le (b i + r i • x) (b i)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r i)] at hnorm
    have hz (y : E) (hy : R ≤ ‖y‖) : f y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy.not_gt (by simpa using hsub h))
    rw [hz x (by linarith), hz _ (by nlinarith [norm_nonneg x])]

theorem MemLp.tendsto_eLpNorm_comp_add_smul_sub (hf : MemLp f p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hb : Tendsto b l (𝓝 0)) (hr : Tendsto r l (𝓝 1)) :
    Tendsto (fun i => eLpNorm ((fun x => f (b i + r i • x)) - f) p μ) l (𝓝 0) := by
  let S i (x : E) := b i + r i • x
  let C := (2 : ℝ≥0∞) ^ (1 / p).toReal
  refine hf.tendsto_zero_of_dense hp' (A := fun i g => eLpNorm (g ∘ S i - g) p μ)
    (C := C + 1) (by unfold C; finiteness) ?_ (fun g hg hc _ => tendsto_comp_of_compact hg hc hb hr)
  have ht := ((hr.pow (Module.finrank ℝ E)).inv₀ (by simp)).abs
  filter_upwards [hr.eventually_ne one_ne_zero,
    ht.eventually (gt_mem_nhds (by simp : |((1 : ℝ) ^ Module.finrank ℝ E)⁻¹| < 2))]
    with i hi hi' g _
  have hc : eLpNorm ((f - g) ∘ S i) p μ ≤ C * eLpNorm (f - g) p μ := by
    change eLpNorm (fun x => (f - g) (b i + r i • x)) p μ ≤ _
    rw [μ.eLpNorm_comp_add_smul_univ _ _ hi]
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg) _
    simpa using ENNReal.ofReal_le_ofReal hi'.le
  have he : f ∘ S i - f = ((f - g) ∘ S i - (f - g)) + (g ∘ S i - g) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    abel
  rw [he, add_mul, one_mul]
  exact (eLpNorm_add_le hp).trans (add_le_add
    ((eLpNorm_sub_le hp).trans (add_le_add hc le_rfl)) le_rfl)

theorem MemLp.tendsto_eLpNorm_translate_sub (hf : MemLp f p μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    Tendsto (fun h => eLpNorm ((fun x => f (x - h)) - f) p μ) (𝓝 0) (𝓝 0) := by
  simpa only [one_smul, sub_eq_add_neg, add_comm] using!
    hf.tendsto_eLpNorm_comp_add_smul_sub hp hp'
      (show Tendsto (fun h : E => -h) (𝓝 0) (𝓝 0) by simpa using (continuous_neg.tendsto (0 : E)))
      tendsto_const_nhds

/-- Restrict the argument to any measurable set mapped into itself eventually.
Only the values on the set matter. -/
theorem MemLp.tendsto_eLpNorm_comp_add_smul_sub_restrict {s : Set E}
    (hf : MemLp f p (μ.restrict s)) (hs : MeasurableSet s) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hb : Tendsto b l (𝓝 0)) (hr : Tendsto r l (𝓝 1))
    (hm : ∀ᶠ i in l, MapsTo (fun x => b i + r i • x) s s) :
    Tendsto (fun i => eLpNorm ((fun x => f (b i + r i • x)) - f) p (μ.restrict s)) l (𝓝 0) := by
  have h := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tendsto_eLpNorm_comp_add_smul_sub hp hp' hb hr) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with i hi
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [Pi.sub_apply, indicator_of_mem hx, indicator_of_mem (hi hx)]

/-- Strong convergence is preserved by scalar factors tending to one. -/
theorem MemLp.tendsto_eLpNorm_smul_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u : X → F} {v : ι → X → F} (hu : MemLp u p ν) (hp : 1 ≤ p)
    (hv : Tendsto (fun i => eLpNorm (v i - u) p ν) l (𝓝 0)) (hr : Tendsto r l (𝓝 1)) :
    Tendsto (fun i => eLpNorm (r i • v i - u) p ν) l (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.mul hr.enorm (Or.inr ENNReal.zero_ne_top) hv (Or.inr (by simp))
  have h₂ := ENNReal.Tendsto.mul_const (hr.sub_const 1).enorm (Or.inr hu.eLpNorm_lt_top.ne)
  have h := h₁.add h₂
  rw [mul_zero, sub_self, enorm_zero, zero_mul, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun i => ?_
  have he : r i • v i - u = r i • (v i - u) + (r i - 1) • u := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  exact (eLpNorm_add_le hp).trans (by simp only [eLpNorm_const_smul]; exact le_rfl)

end MeasureTheory
