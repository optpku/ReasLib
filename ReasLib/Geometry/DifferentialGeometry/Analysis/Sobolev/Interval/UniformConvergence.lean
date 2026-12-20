/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Sobolev.Trace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Derivative.DifferentialComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.UniformConvergence

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem memLp_Icc_of_lipschitz {f : ℝ → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image hf.continuous).isBounded.exists_norm_le
  apply MemLp.of_bound hf.continuous.aestronglyMeasurable R
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hR (f x) (mem_image_of_mem f hx)

private theorem memLp_deriv_Icc_of_lipschitz {f : ℝ → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) : MemLp (deriv f) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  exact MemLp.of_bound (aestronglyMeasurable_deriv f _) K
    (Eventually.of_forall fun x => norm_deriv_le_of_lipschitz hf)

theorem norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ ^ 2 ≤ (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) +
      2 * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let q (t : ℝ) := ‖f t‖ ^ 2
  let p (t : ℝ) := ‖f t‖ * ‖deriv f t‖
  have hfm : MemLp f 2 μ := memLp_Icc_of_lipschitz hf
  have hdfm : MemLp (deriv f) 2 μ := memLp_deriv_Icc_of_lipschitz hf
  have hp : Integrable p μ := hfm.norm.integrable_mul hdfm.norm
  have hqm : Integrable q μ :=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hholder : (∫ t, p t ∂μ) ≤
      Real.sqrt (∫ t, q t ∂μ) * Real.sqrt (∫ t, ‖deriv f t‖ ^ 2 ∂μ) := by
    have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hfm
    have hdf' : MemLp (deriv f) (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hdfm
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hdf'
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  -- Trace the scalar norm, using the derivative of the original curve as a majorant.
  let g : ℝ → ℝ := (‖·‖) ∘ f
  have hg : LipschitzWith (1 * K) g := lipschitzWith_one_norm.comp hf
  let S := {t | DifferentiableAt ℝ f t} ∩ {t | DifferentiableAt ℝ g t}
  have hS : MeasurableSet S :=
    (measurableSet_of_differentiableAt ℝ f).inter (measurableSet_of_differentiableAt ℝ g)
  have hnull : volume ((fun t => ‖g t‖ ^ 2) '' (Icc (0 : ℝ) 1 \ S)) = 0 := by
    have hgood : ∀ᵐ t ∂volume, t ∈ S :=
      hf.ae_differentiableAt_real.and hg.ae_differentiableAt_real
    have hn : volume (Icc (0 : ℝ) 1 \ S) = 0 :=
      measure_mono_null (sdiff_subset_compl _ _) (ae_iff.mp hgood)
    rw [show (fun t => ‖g t‖ ^ 2) = (fun y : ℝ => ‖y‖ ^ 2) ∘ g from rfl, Set.image_comp]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun y _ => (hasDerivAt_id' y).norm_sq.differentiableAt.differentiableWithinAt)
      (volume_image_eq_zero_of_lipschitz hg hn)
  have h := _root_.Sobolev.enorm_sq_le_lintegral_energy (B := fun t => ‖deriv f t‖)
    zero_lt_one hx hg.continuous.continuousOn hS hnull (by
      intro t ht
      have ht₁ : DifferentiableAt ℝ f t := ht.2.1
      have ht₂ : DifferentiableAt ℝ g t := ht.2.2
      refine ⟨_, ht₂.hasDerivAt, ?_⟩
      simpa only [fderiv_apply_one_eq_deriv, NNReal.coe_one, one_mul] using
        DifferentialGeometry.Analysis.norm_differential_comp_le
          ht₁.hasFDerivAt ht₂.hasFDerivAt lipschitzWith_one_norm (1 : ℝ))
  simp only [sub_zero, div_one, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    g, Function.comp_def, norm_norm] at h
  change ENNReal.ofReal (q x) ≤ (∫⁻ t, ENNReal.ofReal (q t) ∂μ) +
    ∫⁻ t, ENNReal.ofReal (2 * p t) ∂μ at h
  have hq : 0 ≤ ∫ t, q t ∂μ := integral_nonneg fun t => sq_nonneg _
  have hp' : 0 ≤ 2 * ∫ t, p t ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun t => by unfold p; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hqm (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hp.const_mul 2)
      (Eventually.of_forall fun _ => by unfold p; positivity),
    integral_const_mul, ← ENNReal.ofReal_add hq hp',
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hq hp')] at h
  exact h.trans (by
    change (∫ t, q t ∂μ) + 2 * ∫ t, p t ∂μ ≤ _
    nlinarith only [hholder])

theorem norm_sub_sq_le_integral_norm_sub_sq_add_deriv_of_lipschitz
    {a b : ℝ → F} {K L : ℝ≥0} (ha : LipschitzWith K a) (hb : LipschitzWith L b)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖a x - b x‖ ^ 2 ≤ (∫ t in Icc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) +
      2 * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) *
        Real.sqrt (2 * ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2) := by
  have ham := memLp_deriv_Icc_of_lipschitz ha
  have hbm := memLp_deriv_Icc_of_lipschitz hb
  have habm := memLp_deriv_Icc_of_lipschitz (ha.sub hb)
  have hai := (memLp_two_iff_integrable_sq_norm ham.aestronglyMeasurable).mp ham
  have hbi := (memLp_two_iff_integrable_sq_norm hbm.aestronglyMeasurable).mp hbm
  have habi := (memLp_two_iff_integrable_sq_norm habm.aestronglyMeasurable).mp habm
  have he : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun t => a t - b t) t‖ ^ 2) ≤
      2 * ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae habi ((hai.add hbi).const_mul 2)
    filter_upwards [ae_restrict_of_ae ha.ae_differentiableAt_real,
      ae_restrict_of_ae hb.ae_differentiableAt_real] with t hat hbt
    change ‖deriv (fun t => a t - b t) t‖ ^ 2 ≤
      2 * (‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2)
    rw [deriv_fun_sub hat hbt]
    have hnorm := norm_sub_le (deriv a t) (deriv b t)
    nlinarith [norm_nonneg (deriv a t - deriv b t),
      norm_nonneg (deriv a t), norm_nonneg (deriv b t),
      sq_nonneg (‖deriv a t‖ - ‖deriv b t‖)]
  apply (norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz (ha.sub hb) hx).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem tendstoUniformlyOn_sub_zero_of_tendsto_integral_norm_sub_sq_of_deriv_bound
    (a b : ℕ → ℝ → F) (K L : ℕ → ℝ≥0)
    (ha : ∀ n, LipschitzWith (K n) (a n)) (hb : ∀ n, LipschitzWith (L n) (b n))
    {D : ℝ} (hD : ∀ n,
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (a n) t‖ ^ 2 + ‖deriv (b n) t‖ ^ 2) ≤ D)
    (hlim : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2)
      atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n t => a n t - b n t) (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
  let I (n : ℕ) := ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2
  let R (n : ℕ) := I n + 2 * Real.sqrt (I n) * Real.sqrt (2 * D)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [R, I, Function.comp_def, Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
      hlim.add ((hs.const_mul 2).mul_const (Real.sqrt (2 * D)))
  have hbnd (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖a n x - b n x‖ ^ 2 ≤ R n := by
    apply (norm_sub_sq_le_integral_norm_sub_sq_add_deriv_of_lipschitz (ha n) (hb n) hx).trans
    dsimp only [R, I]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hD n) (by norm_num))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_order.1 hR).2 (ε ^ 2) (sq_pos_of_pos hε))] with n hn
  intro x hx
  have hs := (hbnd n x hx).trans_lt hn
  simpa only [dist_zero_left, norm_neg] using (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hs

end DifferentialGeometry.Analysis.Sobolev
