/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import ReasLib.Geometry.Manifold.ContMDiff.Extension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.MeasureTheory.Function.LpSeminorm.Power

/-!
# Chapter 02: Sobolev Approximation Layer

This module packages cutoffs, zero-extension, convolution smoothing, and the
whole-space approximation results used downstream.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal Convolution Pointwise

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem zero_outside_of_tsupport_subset
    {Ω : Set E} {f : E → ℝ}
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) :
    f x = 0 := by
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))

omit [NeZero d] in
@[deprecated_arg hf _hf (since := "2026-12-15")]
theorem fderiv_apply_zero_outside_of_tsupport_subset
    {Ω : Set E} {f : E → ℝ}
    (_hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) (i : Fin d) :
    (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hsub h))]
  rfl

/-- Extension of a zero-boundary Sobolev witness to the whole space. -/
noncomputable def zeroExtendMemW1pWitnessP
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω)
    (hw : MemW1pWitness (ENNReal.ofReal p) v Ω) :
    MemW1pWitness (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  exact hv.zeroExtend hΩ hw Set.univ

omit [NeZero d] in
private lemma tsupport_convolution_subset_cthickening
    {κ u : E → ℝ} {r : ℝ}
    (hκ : Function.support κ ⊆ Metric.closedBall (0 : E) r)
    (hu : HasCompactSupport u) :
    tsupport (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening r (tsupport u) := by
  let _ := hu
  have hsupport :
      Function.support (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
        ⊆ Function.support κ + Function.support u :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hsum :
      Function.support κ + Function.support u ⊆ Metric.cthickening r (tsupport u) := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have ha_ball : a ∈ Metric.closedBall (0 : E) r := hκ ha
    have hb_tsupport : b ∈ tsupport u := subset_tsupport u hb
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := b) (δ := r)
      (tsupport u) hb_tsupport ?_
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using ha_ball
  simpa [tsupport] using
    closure_minimal (hsupport.trans hsum) isClosed_cthickening

omit [NeZero d] in
private lemma tsupport_normed_convolution_subset_cthickening
    (φ : ContDiffBump (0 : E)) {u : E → ℝ}
    (hu : HasCompactSupport u) :
    tsupport ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening φ.rOut (tsupport u) :=
  tsupport_convolution_subset_cthickening
    (r := φ.rOut)
    (fun x hx => (Metric.mem_ball.1 ((by simpa [φ.support_normed_eq] using hx))).le)
    hu

private noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := (((n : ℝ) + 1)⁻¹) / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hr_pos : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    nlinarith

omit [NeZero d] in
private lemma tendsto_shrinkingBump_rOut :
    Tendsto (fun n => (shrinkingBump (d := d) n).rOut) atTop (nhds 0) := by
  have h :
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [shrinkingBump] using h

omit [NeZero d] in
private theorem eLpNorm_normedConvolution_le
    (φ : ContDiffBump (0 : E))
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (ENNReal.ofReal p) volume ≤
    eLpNorm f (ENNReal.ofReal p) volume := by
  let ψ : E → ℝ := φ.normed volume
  let ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ y)
  let ν : Measure E := volume.withDensity ρ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hp_toReal : (ENNReal.ofReal p).toReal = p := by
    simp [hp_pos.le]
  have hρ_meas : Measurable ρ := by
    exact φ.continuous_normed.measurable.ennreal_ofReal
  have hρ_lt_top : ∀ᵐ y ∂volume, ρ y < ∞ := by
    filter_upwards with y
    simp [ρ]
  have hρ_ne_top : ∀ᵐ y ∂volume, ρ y ≠ ∞ := by
    filter_upwards [hρ_lt_top] with y hy
    exact hy.ne
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = volume.withDensity ρ by rfl, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      φ.integrable_normed (Filter.Eventually.of_forall φ.nonneg_normed)]
    simpa [ρ, ψ] using φ.integral_normed (μ := volume)
  have hf_loc : LocallyIntegrable f volume := by
    exact hf.locallyIntegrable
      (by simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
  have hh_int : Integrable (fun x => ‖f x‖ ^ p) volume := by
    simpa [hp_toReal] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hψ_int : Integrable ψ volume := by
    simpa [ψ] using φ.integrable_normed
  have hψ_cont : Continuous ψ := by
    simpa [ψ] using φ.continuous_normed
  have hψ_cpt : HasCompactSupport ψ := by
    simpa [ψ] using φ.hasCompactSupport_normed (μ := volume)
  have hconv_cont :
      Continuous (((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ) := by
    exact hψ_cpt.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hf_loc
  have hpointwise :
      ∀ x : E,
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ≤
          (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
    intro x
    have hce_f :
        ConvolutionExistsAt ψ f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (hψ_cpt.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hf_loc) x
    have hce_h :
        ConvolutionExistsAt ψ (fun y => ‖f y‖ ^ p) x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (hψ_cpt.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hh_int.locallyIntegrable) x
    have hconv_ν :
        ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) = ∫ y, f (x - y) ∂ν := by
      rw [show ν = volume.withDensity ρ by rfl]
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
      rw [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have h_int_norm_vol :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖) volume := by
      refine hce_f.integrable.norm.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y]
    have h_int_norm :
        Integrable (fun y => ‖f (x - y)‖) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using h_int_norm_vol
    have h_int_rpow_vol :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖ ^ p) volume := by
      refine hce_h.integrable.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have h_int_rpow :
        Integrable (fun y => ‖f (x - y)‖ ^ p) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using h_int_rpow_vol
    have hnorm_le : ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ≤ ∫ y, ‖f (x - y)‖ ∂ν := by
      rw [hconv_ν]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hJensen :
        (∫ y, ‖f (x - y)‖ ∂ν) ^ p ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := by
      have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ p) := convexOn_rpow hp
      have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Ici (0 : ℝ)) := by
        exact continuousOn_id.rpow_const (by
          intro t ht
          exact Or.inr hp_pos.le)
      have hmem : ∀ᵐ y ∂ν, ‖f (x - y)‖ ∈ Set.Ici (0 : ℝ) := by
        filter_upwards with y
        exact norm_nonneg _
      exact hconv.map_integral_le hcont isClosed_Ici hmem h_int_norm h_int_rpow
    calc
      ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p
          ≤ (∫ y, ‖f (x - y)‖ ∂ν) ^ p := by
            exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le
      _ ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := hJensen
      _ = ∫ y, ψ y * ‖f (x - y)‖ ^ p ∂volume := by
            rw [show ν = volume.withDensity ρ by rfl]
            rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
            refine integral_congr_ae ?_
            filter_upwards with y
            simp [ρ, ψ, φ.nonneg_normed y, mul_comm]
      _ = (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
            simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, mul_comm]
  have hconv_h_int :
      Integrable (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) volume := by
    exact hψ_int.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hh_int
  have hpow_int :
      Integrable (fun x =>
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p) volume := by
    refine Integrable.mono' hconv_h_int ?_ ?_
    · exact (hconv_cont.norm.rpow_const (by intro x; exact Or.inr hp_pos.le)).aestronglyMeasurable
    · filter_upwards with x
      have hnonneg : 0 ≤ |((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)| ^ p := by
        positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpointwise x
  have h_int_le :
      ∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume ≤
        ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume := by
    refine integral_mono_ae hpow_int hconv_h_int ?_
    filter_upwards with x
    exact hpointwise x
  have h_conv_eq :
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume =
        ∫ x, ‖f x‖ ^ p ∂volume := by
    calc
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume
          = (∫ x, ψ x ∂volume) * (∫ x, ‖f x‖ ^ p ∂volume) := by
              simpa [ContinuousLinearMap.lsmul_apply, mul_comm, mul_left_comm, mul_assoc] using
                (MeasureTheory.integral_convolution
                  (L := ContinuousLinearMap.lsmul ℝ ℝ)
                  (μ := volume) (ν := volume) hψ_int hh_int)
      _ = ∫ x, ‖f x‖ ^ p ∂volume := by
            simp [ψ, φ.integral_normed (μ := volume)]
  have hconv_memLp :
      MemLp ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ)
        (ENNReal.ofReal p) volume := by
    exact (MeasureTheory.integrable_norm_rpow_iff
      hconv_cont.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1 <| by
        simpa [hp_toReal] using hpow_int
  calc
    eLpNorm ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ)
        (ENNReal.ofReal p) volume
      = ENNReal.ofReal ((∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume) ^
        p⁻¹) := by
          simpa [hp_toReal] using
            hconv_memLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂volume) ^ p⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          refine Real.rpow_le_rpow ?_ (h_int_le.trans_eq h_conv_eq) ?_
          · exact integral_nonneg fun _ => by positivity
          · exact inv_nonneg.mpr hp_pos.le
    _ = eLpNorm f (ENNReal.ofReal p) volume := by
          symm
          simpa [hp_toReal] using hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top

omit [NeZero d] in
private theorem normedConvolution_sub_eq
    (φ : ContDiffBump (0 : E)) {f g : E → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume) :
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f y - g y) x) := by
  ext x
  have hce_f := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hf_loc
  have hce_g := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg_loc
  have hf_int :
      Integrable (fun t => φ.normed volume t * f (x - t)) volume := by
    exact (hce_f x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hg_int :
      Integrable (fun t => φ.normed volume t * g (x - t)) volume := by
    exact (hce_g x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub hf_int hg_int]
  congr 1
  ext t
  ring

omit [NeZero d] in
private theorem eLpNorm_normedConvolution_sub_le
    (φ : ContDiffBump (0 : E))
    {p : ℝ} (hp : 1 ≤ p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm
      (fun x =>
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
  rw [normedConvolution_sub_eq (d := d) φ
    (hf.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    (hg.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))]
  exact eLpNorm_normedConvolution_le (d := d) φ hp (hf.sub hg)

omit [NeZero d] in
private theorem tendsto_eLpNorm_normedConvolution_sub_of_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : E → ℝ}
    (hg_cont : Continuous g) (hg_comp : HasCompactSupport g) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  let _ := hp
  let S : Set E := Metric.cthickening 1 (tsupport g)
  let T : Set E := Metric.cthickening (1 + 1) (tsupport g)
  have hS_comp : IsCompact S := hg_comp.isCompact.cthickening (r := 1)
  have hT_comp : IsCompact T := hg_comp.isCompact.cthickening (r := 1 + 1)
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hS_finite : volume S < ∞ := hS_comp.measure_lt_top
  have hS_sub_T : S ⊆ T := by
    simpa [S, T] using (cthickening_mono (show (1 : ℝ) ≤ 1 + 1 by norm_num) (tsupport g))
  have hg_support_sub : Function.support g ⊆ S := by
    intro x hx
    exact Metric.mem_cthickening_of_dist_le (x := x) (y := x) (δ := 1)
      (tsupport g) (subset_tsupport g hx) (by simp)
  have huc : UniformContinuousOn g T := hT_comp.uniformContinuousOn_of_continuous
    hg_cont.continuousOn
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  let M : ℝ≥0∞ := volume S ^ ((1 : ℝ) / (ENNReal.ofReal p).toReal)
  have hM_top : M ≠ ∞ := by
    simp [M, hS_finite.ne]
  let C : ℝ := M.toReal + 1
  have hC_pos : 0 < C := by
    have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    dsimp [C]
    linarith
  let ε0 : ℝ := εr / C
  have hε0_pos : 0 < ε0 := by
    dsimp [ε0]
    positivity
  rcases Metric.uniformContinuousOn_iff.mp huc ε0 hε0_pos with ⟨δ0, hδ0_pos, hδ0⟩
  let δ : ℝ := min δ0 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ0_pos zero_lt_one
  have hsmall :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut < δ := by
    exact (tendsto_order.1 tendsto_shrinkingBump_rOut).2 _ hδ_pos
  filter_upwards [hsmall] with n hn
  have hrOut_le_one : (shrinkingBump (d := d) n).rOut ≤ 1 := by
    exact le_trans hn.le (min_le_right _ _)
  have hconv_support_sub :
      Function.support
          (((shrinkingBump (d := d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
        ⊆ S := by
    intro x hx
    have hts :
        tsupport
            (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g))
          ⊆ S := by
      refine (tsupport_normed_convolution_subset_cthickening (d := d) (shrinkingBump (d := d) n)
        hg_comp).trans ?_
      simpa [S] using cthickening_mono hrOut_le_one (tsupport g)
    exact hts (subset_tsupport _ hx)
  have hdist :
      ∀ x : E,
        dist
            (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
              x)
            (g x) ≤ ε0 := by
    intro x
    by_cases hx : x ∈ S
    · have hxT : x ∈ T := hS_sub_T hx
      refine (shrinkingBump (d := d) n).dist_normed_convolution_le hg_cont.aestronglyMeasurable ?_
      intro y hy
      have hyT : y ∈ T := by
        have hyS :
            y ∈ Metric.cthickening 1 S := by
          refine Metric.mem_cthickening_of_dist_le (x := y) (y := x) (δ := 1) S hx ?_
          exact le_trans hy.le hrOut_le_one
        have hyT' : y ∈ Metric.cthickening 1 (Metric.cthickening 1 (tsupport g)) := by
          simpa [S] using hyS
        have hyT'' : y ∈ Metric.cthickening (1 + 1) (tsupport g) := by
          simpa [S, cthickening_cthickening (show (0 : ℝ) ≤ 1 by positivity)
            (show (0 : ℝ) ≤ 1 by positivity) (tsupport g)] using hyT'
        simpa [T] using hyT''
      exact (hδ0 y hyT x hxT (lt_of_lt_of_le hy (le_trans hn.le (min_le_left _ _)))).le
    · have hconvx :
          (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
            = 0 := by
        exact zero_outside_of_tsupport_subset
          (Ω := S)
          ((tsupport_normed_convolution_subset_cthickening (d := d) (shrinkingBump (d := d) n)
            hg_comp).trans
            (by simpa [S] using cthickening_mono hrOut_le_one (tsupport g)))
          hx
      have hgx : g x = 0 := zero_outside_of_tsupport_subset (Ω := S)
        (show tsupport g ⊆ S by
          intro y hy
          exact Metric.mem_cthickening_of_dist_le (x := y) (y := y) (δ := 1)
            (tsupport g) hy (by simp))
        hx
      simp [hconvx, hgx, hε0_pos.le]
  have hbound :
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε0 * M := by
    have hconv_cont : Continuous
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
      (shrinkingBump (d := d) n).hasCompactSupport_normed.continuous_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (shrinkingBump (d := d) n).continuous_normed (hg_cont.locallyIntegrable (μ := volume))
    refine eLpNorm_sub_le_of_dist_bdd
      (μ := volume) (p := ENNReal.ofReal p) (s := S) (hp := by simp)
      hS_meas.nullMeasurableSet hε0_pos.le
      (hconv_cont.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable) hdist ?_ ?_
    · intro x hx
      exact hconv_support_sub hx
    · exact hg_support_sub
  have hfinal :
      ENNReal.ofReal ε0 * M < ε := by
    have hM_eq : M = ENNReal.ofReal (M.toReal) := by
      exact (ENNReal.ofReal_toReal hM_top).symm
    have hlt_real : ε0 * M.toReal < εr := by
      dsimp [ε0, C]
      have hfrac_lt_one : M.toReal / (M.toReal + 1) < 1 := by
        have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        have hden_pos : 0 < M.toReal + 1 := by linarith
        have hnum_lt : M.toReal < M.toReal + 1 := by linarith
        exact (div_lt_one hden_pos).2 hnum_lt
      have hmul_lt : εr * (M.toReal / (M.toReal + 1)) < εr := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (mul_lt_mul_of_pos_left hfrac_lt_one hεr_pos)
      have hcalc :
          εr / (M.toReal + 1) * M.toReal = εr * (M.toReal / (M.toReal + 1)) := by
        field_simp [show M.toReal + 1 ≠ 0 by linarith]
      simpa [hcalc] using hmul_lt
    have hlt_ofReal :
        ENNReal.ofReal ε0 * M < ENNReal.ofReal εr := by
      rw [hM_eq, ← ENNReal.ofReal_mul (show 0 ≤ ε0 by positivity),
        ENNReal.ofReal_lt_ofReal_iff hεr_pos]
      exact hlt_real
    simpa [εr, hε_top] using hlt_ofReal
  exact hbound.trans hfinal.le

omit [NeZero d] in
private theorem tendsto_eLpNorm_normedConvolution_sub
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              f x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  have hε3_pos : 0 < εr / 3 := by positivity
  obtain ⟨g, hg_comp, hg_smooth, hfg⟩ :=
    hf.exist_eLpNorm_sub_le (by simp) (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
      hε3_pos
  have hg_memLp : MemLp g (ENNReal.ofReal p) volume :=
    hg_smooth.continuous.memLp_of_hasCompactSupport hg_comp
  have hmid :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x)
            (ENNReal.ofReal p) volume)
        atTop (nhds 0) :=
    tendsto_eLpNorm_normedConvolution_sub_of_continuous (d := d) hp hg_smooth.continuous hg_comp
  have hconv_diff :
      ∀ n,
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume ≤
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
    intro n
    exact eLpNorm_normedConvolution_sub_le (d := d) (shrinkingBump (d := d) n) hp hf hg_memLp
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmid (ENNReal.ofReal (εr / 3))
      (ENNReal.ofReal_pos.mpr hε3_pos)] with n hn
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have htri :
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x)
        (ENNReal.ofReal p) volume ≤
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
    have hdecomp :
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x) =
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
              +
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x) +
        (fun x => g x - f x) := by
      ext x
      simp [sub_eq_add_neg, add_assoc, add_comm]
      ring
    rw [hdecomp]
    calc
      eLpNorm
          ((fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x) +
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x) +
            (fun x => g x - f x))
          (ENNReal.ofReal p) volume
          ≤
        eLpNorm
            ((fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
                x -
                ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  g) x) +
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x))
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            exact eLpNorm_add_le hp_enn
      _ ≤
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
          gcongr
          exact eLpNorm_add_le hp_enn
  have houter :
      eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := by
    have hfg' : eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal
      (εr / 3) := by
      rw [show (fun x => f x - g x) = f - g by rfl]
      exact hfg
    have hgf' : eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal
      (εr / 3) := by
      have hEq :
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume =
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
        rw [show (fun x => f x - g x) = f - g by rfl,
          show (fun x => g x - f x) = g - f by rfl]
        exact eLpNorm_sub_comm f g (ENNReal.ofReal p) volume
      rw [← hEq]
      exact hfg'
    have hfirst_le :
        eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
                x -
                ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  g) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (εr / 3) := (hconv_diff n).trans hfg'
    calc
      eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume
          ≤
        ENNReal.ofReal (εr / 3) +
          eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x)
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            ENNReal.ofReal (εr / 3) := by
            gcongr
      _ = (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) +
            ENNReal.ofReal (εr / 3) := by ac_rfl
  calc
    eLpNorm
      (fun x =>
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          f x)
      (ENNReal.ofReal p) volume
        ≤
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := htri
    _ ≤ (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := houter
    _ ≤ ε := by
        have hsum : (εr / 3 + εr / 3) + εr / 3 = εr := by ring
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3) (by positivity : 0 ≤ εr / 3),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3 + εr / 3) (by positivity : 0 ≤ εr / 3)]
        simp [hsum, εr, hε_top]

omit [NeZero d] in
/-- Weak gradients of the same `W^{1,p}` function agree a.e. on the source open
set. -/
theorem MemW1pWitness.ae_eq_p
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hw₁ hw₂ : MemW1pWitness (ENNReal.ofReal p) f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  exact hw₁.weakGrad_ae_eq_of_one_le hΩ h h hw₂

omit [NeZero d] in
/-- Two `W^{1,2}` witnesses on an open set have a.e.-equal gradients. -/
theorem MemW1pWitness.ae_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hw₁ hw₂ : MemW1pWitness 2 f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by
  exact hw₁.weakGrad_ae_eq_of_one_le hΩ (by norm_num) (by norm_num) hw₂

omit [NeZero d] in
private theorem convolution_fderiv_eq_convolution_weakPartial_univ
    {u g φ : E → ℝ} {i : Fin d}
    (hweak : HasWeakPartialDeriv i g u Set.univ)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) :
    ∀ x,
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  intro x
  let T : Homeomorph E E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ : E → ℝ := φ ∘ T
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (T : E → E))
    rw [show (T : E → E) = fun t => x + -t by
      funext t
      rfl]
    exact hφ_smooth.comp (contDiff_const.add contDiff_id.neg)
  have hψ_compact : HasCompactSupport ψ := by
    simpa [ψ, T, Function.comp] using hφ_compact.comp_homeomorph T
  have key := hweak ψ hψ_smooth hψ_compact (by simp)
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have hfd :
        HasFDerivAt ψ
          (((fderiv ℝ φ (x + -t)).comp ((0 : E →L[ℝ] E) - 1)) : E →L[ℝ] ℝ) t := by
      change HasFDerivAt (φ ∘ (T : E → E)) _ t
      rw [show (T : E → E) = fun z => x + -z by
        funext z
        rfl]
      have hcomp := (hφ_smooth.differentiable
          (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
        ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg)
      exact hcomp.congr_fderiv (by
        ext z
        simp)
    calc
      (fderiv ℝ ψ t) (EuclideanSpace.single i 1)
        = (((fderiv ℝ φ (x + -t)).comp ((0 : E →L[ℝ] E) - 1))
            (EuclideanSpace.single i 1)) := by
              rw [hfd.fderiv]
      _ = (fderiv ℝ φ (x + -t))
            (((0 : E →L[ℝ] E) - 1) (EuclideanSpace.single i 1)) := by
              rfl
      _ = (fderiv ℝ φ (x + -t)) (- EuclideanSpace.single i 1) := by
            simp
      _ = - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
            simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have hkey' :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      simpa [Measure.restrict_univ] using key
    have hderiv_int :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm

/-- Global smooth compactly supported approximation of a compactly supported
`W^{1,p}` function on `ℝ^d`, in the finite-`p` regime. -/
theorem exists_smooth_compactSupport_W1p_approx_univ_of_one_le
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ)
    (hu_compact : HasCompactSupport u) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n,
        tsupport (φ n) ⊆
          Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  let _ := (inferInstance : NeZero d)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hu_memLp : MemLp u (ENNReal.ofReal p) volume := by
    simpa [Measure.restrict_univ] using hw.memLp
  let φ : ℕ → E → ℝ := fun n =>
    ((shrinkingBump (d := d) n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (shrinkingBump (d := d) n).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      ((shrinkingBump (d := d) n).contDiff_normed)
      (hu_memLp.locallyIntegrable hp_enn)
  · intro n
    apply HasCompactSupport.intro'
      (K := Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u))
      (hu_compact.isCompact.cthickening (r := (shrinkingBump (d := d) n).rOut))
      (hu_compact.isCompact.cthickening (r := (shrinkingBump (d := d) n).rOut)).isClosed
    intro x hx
    exact zero_outside_of_tsupport_subset
      (Ω := Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u))
      (tsupport_normed_convolution_subset_cthickening
        (d := d) (shrinkingBump (d := d) n) hu_compact)
      hx
  · intro n
    exact tsupport_normed_convolution_subset_cthickening
      (d := d) (shrinkingBump (d := d) n) hu_compact
  · simpa [φ] using
      tendsto_eLpNorm_normedConvolution_sub (d := d) hp hu_memLp
  · intro i
    have hGi_memLp : MemLp (fun y => hw.weakGrad y i) (ENNReal.ofReal p) volume := by
      simpa [Measure.restrict_univ] using hw.weakGrad_component_memLp i
    have hEq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) volume) =
          fun n =>
            eLpNorm
              (fun x =>
                ((shrinkingBump (d := d) n).normed volume
                  ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.weakGrad y i)) x -
                  hw.weakGrad x i)
              (ENNReal.ofReal p) volume := by
      funext n
      refine eLpNorm_congr_ae ?_
      filter_upwards with x
      let bump : E → ℝ := (shrinkingBump (d := d) n).normed volume
      let Dbump : E → E →L[ℝ] ℝ := fderiv ℝ bump
      let ei : E := EuclideanSpace.single i 1
      have hbump1 : ContDiff ℝ 1 bump := by
        simpa [bump] using
          ((shrinkingBump (d := d) n).contDiff_normed : ContDiff ℝ 1
            ((shrinkingBump (d := d) n).normed volume))
      have hfd :=
        (shrinkingBump (d := d) n).hasCompactSupport_normed.hasFDerivAt_convolution_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ)
          hbump1
          (hu_memLp.locallyIntegrable hp_enn) x
      have hDbump_cont : Continuous Dbump := by
        simpa [Dbump, bump] using hbump1.continuous_fderiv one_ne_zero
      have hDbump_compact : HasCompactSupport Dbump := by
        simpa [Dbump, bump] using
          ((shrinkingBump (d := d) n).hasCompactSupport_normed.fderiv (𝕜 := ℝ))
      have hfd' :
          (fderiv ℝ (φ n) x) ei =
            (((Dbump ⋆[
                ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) := by
        simpa [φ, bump, Dbump, ei] using
          congrArg (fun A : E →L[ℝ] ℝ => A ei) hfd.fderiv
      have hconv_apply :
          (((Dbump ⋆[
              ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei) =
            (((fun y => (fderiv ℝ bump y) ei)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
        calc
          (((Dbump ⋆[
              ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei)
              =
            ((u ⋆[
              ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] Dbump) x)
                ei := by
                simpa [ContinuousLinearMap.precompL, Dbump] using
                  congrArg (fun F => F x ei)
                    (MeasureTheory.convolution_flip
                      (L := ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := Dbump))
          _ = (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (fun y => Dbump y ei)) x := by
                simpa [Dbump, bump] using
                  (MeasureTheory.convolution_precompR_apply
                    (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                    (μ := volume) (f := u) (g := Dbump)
                    (hf := hu_memLp.locallyIntegrable hp_enn)
                    (hcg := hDbump_compact) (hg := hDbump_cont) (x₀ := x) (x := ei))
          _ = (((fun y => Dbump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
                simpa [smul_eq_mul, mul_comm] using
                  congrArg (fun F => F x)
                    ((MeasureTheory.convolution_flip
                      (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := fun y => Dbump y ei)).symm)
      calc
        (fderiv ℝ (φ n) x) ei - hw.weakGrad x i
          = (((Dbump ⋆[
                ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) - hw.weakGrad x i := by
                  rw [hfd']
        _ = (((fun y =>
              (fderiv ℝ bump y) ei)
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) - hw.weakGrad x i := by
                  rw [hconv_apply]
        _ = ((bump)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.weakGrad y i)) x -
                hw.weakGrad x i := by
                  simpa [ei] using
                    congrArg (fun z => z - hw.weakGrad x i)
                      (convolution_fderiv_eq_convolution_weakPartial_univ
                        (d := d) (i := i) (u := u) (g := fun y => hw.weakGrad y i)
                        (φ := bump)
                        (hw.isWeakGrad i)
                        (by
                          simpa [bump] using
                            ((shrinkingBump (d := d) n).contDiff_normed :
                              ContDiff ℝ (⊤ : ℕ∞) ((shrinkingBump (d := d) n).normed volume)))
                        ((shrinkingBump (d := d) n).hasCompactSupport_normed) x)
    exact hEq ▸ tendsto_eLpNorm_normedConvolution_sub (d := d) hp hGi_memLp

theorem exists_smooth_compactSupport_W1p_approx_univ
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ)
    (hu_compact : HasCompactSupport u) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n,
        tsupport (φ n) ⊆
          Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  exact exists_smooth_compactSupport_W1p_approx_univ_of_one_le hp.le hw hu_compact

omit [NeZero d] in
/-- Extend a weak partial by zero if the support lies in the open set.
Only its intersection with the support of each test function needs a cutoff. -/
theorem HasWeakPartialDeriv.extendOfSupport {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} {i : Fin d} (hw : HasWeakPartialDeriv i g u Ω)
    (hg : LocallyIntegrable g (volume.restrict Ω))
    (hs : tsupport u ⊆ Ω) :
    HasWeakPartialDeriv i (Ω.indicator g) u Set.univ := by
  intro φ hφ hcφ _
  obtain ⟨χ, hχ, hcχ, h1, hsχ, _⟩ :=
    (hcφ.isCompact.inter_left (isClosed_tsupport u)).exists_contMDiff_cutoff
      (I := modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) hΩ (inter_subset_left.trans hs)
  have hz := hw.ae_zero_off hΩ (isClosed_tsupport u) hg
    (Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport)
  let ψ := χ * φ
  have he {x : E} (hx : x ∈ tsupport u) : ψ =ᶠ[𝓝 x] φ := by
    by_cases hxφ : x ∈ tsupport φ
    · simpa only [one_mul] using (h1.filter_mono (nhds_le_nhdsSet ⟨hx, hxφ⟩)).mul
        (EventuallyEq.rfl : φ =ᶠ[𝓝 x] φ)
    · filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
      simp [ψ, image_eq_zero_of_notMem_tsupport (f := φ) hy]
  have h := hw ψ ((contMDiff_iff_contDiff.mp hχ).mul hφ) hcχ.mul_right
    (tsupport_mul_subset_left.trans hsχ)
  have hoff : ∀ x ∉ Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => by rw [zero_outside_of_tsupport_subset hs hx, zero_mul]
  rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  simp_rw [← Set.indicator_mul_left]
  rw [integral_indicator hΩ.measurableSet]
  refine Eq.trans ?_ (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport u
    · rw [(he hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  · filter_upwards [hz] with x hx
    by_cases hx' : x ∈ tsupport u
    · rw [(he hx').eq_of_nhds]
    · rw [hx hx', zero_mul, zero_mul]

/-- Extend a witness using only the support of its function.
This is independent of how its gradient was chosen on a null set. -/
noncomputable def MemW1pWitness.extendOfSupport
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega)
    (hu_sub : tsupport u ⊆ Omega) :
    MemW1pWitness p u Set.univ where
  memLp := by
    rw [Measure.restrict_univ]
    exact hu.memLp.of_restrict_of_ae_zero_off hOmega.measurableSet.nullMeasurableSet
      (Eventually.of_forall fun _ hx => zero_outside_of_tsupport_subset hu_sub hx)
  weakGrad := Omega.indicator hu.weakGrad
  weakGrad_component_memLp i :=
    ((memLp_indicator_iff_restrict hOmega.measurableSet.nullMeasurableSet).mpr hu.weakGrad_memLp
      |>.eval_piLp i).restrict _
  isWeakGrad i := by
    have he : (fun x => (Omega.indicator hu.weakGrad x) i) = Omega.indicator (fun x => hu.weakGrad x i) := by
      funext x
      by_cases hx : x ∈ Omega <;> simp [hx]
    rw [he]
    exact (hu.isWeakGrad i).extendOfSupport hOmega
      ((hu.weakGrad_component_memLp i).locallyIntegrable hp) hu_sub

omit [NeZero d] in
@[simp] theorem MemW1pWitness.extendOfSupport_weakGrad
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega)
    (hu_sub : tsupport u ⊆ Omega) :
    (hu.extendOfSupport hp hOmega hu_sub).weakGrad =
      Omega.indicator hu.weakGrad := rfl

omit [NeZero d] in
/-- Localize a witness without changing either the function or its chosen
weak gradient on the specified compact set. This also works for p = ∞. -/
theorem MemW1pWitness.exists_compactly_supported_localization
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (v : E → ℝ) (w : MemW1pWitness p v Ω),
      HasCompactSupport v ∧ tsupport v ⊆ Ω ∧ EqOn v u K ∧ EqOn w.weakGrad hw.weakGrad K := by
  obtain ⟨χ, hχ, hc, h1, hs, hr⟩ := hK.exists_contMDiff_cutoff
    (I := modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) hΩ hKΩ
  have hd := contMDiff_iff_contDiff.mp hχ
  obtain ⟨B, hb⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  have hχb (x : E) : |χ x| ≤ 1 := by
    obtain ⟨hl, hr'⟩ := hr (mem_range_self x)
    exact (abs_of_nonneg hl).trans_le hr'
  let w := hw.mulSmoothBoundedP hp hΩ hd zero_le_one ((norm_nonneg _).trans (hb 0)) hχb hb
  refine ⟨_, w, hc.mul_right, (tsupport_smul_subset_left χ u).trans hs, ?_, ?_⟩
  · intro x hx
    have he : χ x = 1 := (h1.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
    exact (congrArg (· * u x) he).trans (one_mul _)
  · intro x hx
    have he : χ =ᶠ[𝓝 x] fun _ => 1 := h1.filter_mono (nhds_le_nhdsSet hx)
    ext i
    simp [w, MemW1pWitness.mulSmoothBoundedP, he.eq_of_nhds, he.fderiv_eq]

/-- Approximation on any open set, including the endpoint p = 1.
No support hypothesis on the representative of the weak gradient is needed. -/
theorem exists_smooth_W1p_approx_of_supportedWitness_of_one_le
    {Ω K : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hK_compact : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
  have hc : HasCompactSupport u := hK_compact.of_isClosed_subset (isClosed_tsupport u) hu_sub
  let w := hw.extendOfSupport hq hΩ (hu_sub.trans hKΩ)
  obtain ⟨φ, hs, hcomp, ht, hv, hg⟩ :=
    exists_smooth_compactSupport_W1p_approx_univ_of_one_le hp w hc
  obtain ⟨δ, hδ, hδΩ⟩ := hK_compact.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_shrinkingBump_rOut (d := d)).eventually (gt_mem_nhds hδ))
  obtain ⟨h, h'⟩ := w.tendstoInLp_of_approximation hs hcomp
    (by simpa using hv) (fun i => by simpa using hg i)
  rw [Measure.restrict_univ] at h h'
  have hsub : volume.restrict Ω ≤ volume := Measure.restrict_le_self
  have he : w.weakGrad =ᵐ[volume.restrict Ω] hw.weakGrad := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact Set.indicator_of_mem hx _
  have hmono : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨fun n => φ (n + N), fun n => hs _, fun n => hcomp _, fun n => ?_,
    ((h.mono_measure hsub).subsequence hmono).tendsto_eLpNorm, fun i => ?_⟩
  · exact (ht _).trans ((cthickening_subset_of_subset _ hu_sub).trans
      ((cthickening_mono (hN _ (Nat.le_add_left N n)).le K).trans hδΩ))
  · have hg' := ((h'.mono_measure hsub).congr (fun _ => EventuallyEq.rfl) he).eval_piLp i
    simpa only [Pi.sub_apply, gradient_apply_eq_fderiv_single, Function.comp_apply] using!
      (hg'.subsequence hmono).tendsto_eLpNorm

@[deprecated_arg hgrad_sub _hgrad_sub (since := "2026-12-15")]
theorem exists_smooth_W1p_approx_of_supportedWitness
    {Ω K : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hK_compact : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K)
    (_hgrad_sub : ∀ i : Fin d, tsupport (fun x => hw.weakGrad x i) ⊆ K) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by
  exact exists_smooth_W1p_approx_of_supportedWitness_of_one_le hΩ hp.le hw hK_compact hKΩ hu_sub


/-- Smooth approximation of a Sobolev witness on a relatively compact part of
its domain. The approximants have compact support in the original domain. -/
theorem MemW1pWitness.exists_smooth_approx_on_compact
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp' : p ≠ ∞) {Ω K S : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hS : S ⊆ K) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ Ω) ∧
      TendstoInLp p (volume.restrict S) φ u ∧
      TendstoInLp p (volume.restrict S) (fun n => gradient (φ n)) hw.weakGrad := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 1 ≤ q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, by simpa using ENNReal.toReal_mono hp' hp.out, (ENNReal.ofReal_toReal hp').symm⟩
  obtain ⟨v, w, hc, hs, he, he'⟩ := hw.exists_compactly_supported_localization hp.out hΩ hK hKΩ
  obtain ⟨φ, hφ, hcomp, hsub, hv, hg⟩ := exists_smooth_W1p_approx_of_supportedWitness_of_one_le
    hΩ hq w hc.isCompact hs Subset.rfl
  obtain ⟨hu, hgrad⟩ := w.tendstoInLp_of_approximation hφ hcomp hv hg
  have hμ : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono (hS.trans hKΩ) le_rfl
  have hmem : ∀ᵐ x ∂volume.restrict S, x ∈ K :=
    ae_mono (Measure.restrict_mono hS le_rfl) (ae_restrict_mem hK.measurableSet)
  refine ⟨φ, hφ, hcomp, hsub, (hu.mono_measure hμ).congr (fun _ => EventuallyEq.rfl) ?_,
    (hgrad.mono_measure hμ).congr (fun _ => EventuallyEq.rfl) ?_⟩
  · exact hmem.mono fun _ hx => he hx
  · exact hmem.mono fun _ hx => he' hx

/-- Localization by compact support. A finite-`p` Sobolev function whose
support is compactly contained in an open set belongs to `W₀^{1,p}`. -/
theorem memW01p_of_memW1p_of_tsupport_subset_of_one_le
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    MemW01p (ENNReal.ofReal p) u Ω := by
  obtain ⟨φ, hφ⟩ := exists_smooth_W1p_approx_of_supportedWitness_of_one_le
    hΩ hp hu.someWitness hu_compact.isCompact hu_sub Subset.rfl
  exact ⟨hu, hu.someWitness, φ, hφ⟩

/-- A compactly supported Sobolev witness yields zero boundary data
for any finite exponent from one onwards. -/
theorem MemW1pWitness.memW01p_of_hasCompactSupport {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp' : p ≠ ∞) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness p u Ω) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    MemW01p p u Ω := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 1 ≤ q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, by simpa using ENNReal.toReal_mono hp' hp.out, (ENNReal.ofReal_toReal hp').symm⟩
  exact memW01p_of_memW1p_of_tsupport_subset_of_one_le hΩ hq hw.memW1p hc hs

theorem memW01p_of_memW1p_of_tsupport_subset
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    MemW01p (ENNReal.ofReal p) u Ω := by
  exact memW01p_of_memW1p_of_tsupport_subset_of_one_le hΩ hp.le hu hu_compact hu_sub

/-- The Sobolev inequality on every open set for zero boundary data.
The constant only depends on the dimension and exponent. -/
theorem MemW01p.sobolev {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) {u : E → ℝ}
    (hu : MemW01p (ENNReal.ofReal p) u Ω) (hw : MemW1pWitness (ENNReal.ofReal p) u Ω) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (CGns d p) * eLpNorm hw.weakGrad (ENNReal.ofReal p) (volume.restrict Ω) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨φ, hs, hc, -, h, k⟩ := hu.exists_tendstoInLp_indicator hΩ hw
  have ht := sobolev_of_tendstoInLp hp hpd (fun n => (hs n).of_le (by simp)) hc h k
  simpa only [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet] using ht

/-- The exponent-two estimate directly in the notation for H¹₀. -/
theorem MemW01p.sobolev_two {Ω : Set E} (hΩ : IsOpen Ω) (hd : 2 < (d : ℝ))
    {u : E → ℝ} (hu : MemW01p 2 u Ω) (hw : MemW1pWitness 2 u Ω) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) (volume.restrict Ω) ≤
      ENNReal.ofReal (CGns d 2) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict Ω) := by
  rw [eLpNorm_norm _ hw.weakGrad_memLp.aestronglyMeasurable]
  have h : MemW01p (ENNReal.ofReal 2) u Ω := by simpa using hu
  simpa only [MemW1pWitness.castExponent_weakGrad, ENNReal.ofReal_ofNat] using
    h.sobolev hΩ (by norm_num) hd (hw.castExponent (by simp))

/-- Restrict the Sobolev estimate to any set. This is the form used for
level sets in the iteration, with the critical exponent already simplified. -/
theorem MemW01p.integral_sq_le_on_set {Ω : Set E} (hΩ : IsOpen Ω) (hd : 2 < (d : ℝ))
    {u : E → ℝ} (hu : MemW01p 2 u Ω) (hw : MemW1pWitness 2 u Ω) {S : Set E}
    (hS : volume.restrict Ω S ≠ ∞) :
    (∫ x in S, |u x| ^ 2 ∂volume.restrict Ω) ≤
      (CGns d 2) ^ 2 * (∫ x in Ω, ‖hw.weakGrad x‖ ^ 2) *
        ((volume.restrict Ω).real S) ^ (2 / (d : ℝ)) := by
  have h := hu.sobolev_two hΩ hd hw
  rw [eLpNorm_norm _ hw.weakGrad_memLp.aestronglyMeasurable] at h
  let q := (d : ℝ) * 2 / ((d : ℝ) - 2)
  have hq : 2 ≤ q := by
    refine (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 2)).mpr ?_
    linarith
  have hp : 2 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have he : 1 - 2 / (ENNReal.ofReal q).toReal = 2 / (d : ℝ) := by
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
    have hd₀ : (0 : ℝ) < d := by linarith
    have hd₂ : (0 : ℝ) < d - 2 := by linarith
    dsimp [q]
    field_simp
    ring
  simpa only [Real.norm_eq_abs, he] using
    hw.weakGrad_memLp.integral_norm_sq_restrict_le_of_eLpNorm_le hp (C_gns_nonneg d 2) h hS

/-- Whole-space Sobolev inequality specialized to the `MemW₀^{1,p}` data
already stored in the `MemW₀^{1,p}` witness predicate. -/
theorem sobolev_of_memW01p_univ
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hu : MemW01p (ENNReal.ofReal p) u Set.univ volume) :
    ∃ hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ volume,
      eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
        ENNReal.ofReal (CGns d p) *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p) volume := by
  let w := hu.memW1p.someWitness
  refine ⟨w, ?_⟩
  have h := hu.sobolev isOpen_univ hp hpd w
  have hm := w.weakGrad_memLp.aestronglyMeasurable
  rw [Measure.restrict_univ] at h hm
  rw [eLpNorm_norm _ hm]
  exact h

end DeGiorgi
