/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1ComplFromDom
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.WeakPartialOnVolume
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.GradientH1LipschitzBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.WeakPartialLimit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.IntegralIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.VariationalLaplacian
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainChartData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearSmooth
open DifferentialGeometry.Analysis.Laplacian.ChartPulledIntegralContinuity
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentityIntegralForm
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The weighted coordinate realization of an L² class. -/
noncomputable def chartPushedRawLpFromLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)) :=
  chartWeightedPullback g α F

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushedRawLpFromLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        ((F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  exact chartWeightedPullback_coeFn_raw g α F

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushedRawLpFromLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto F atTop (𝓝 F_lim)) :
    Tendsto (fun n => chartPushedRawLpFromLp (I := I) (M := M) g α (F n))
      atTop (𝓝 (chartPushedRawLpFromLp (I := I) (M := M) g α F_lim)) := by
  exact ((chartWeightedPullback (F := ℝ) (p := 2) g α).continuous.tendsto F_lim).comp h_tendsto

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma setIntegral_density_eq_integral_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (f ψ : EuclN → ℝ) :
    ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y * f y * ψ y
      ∂(volume : Measure EuclN) =
    ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α, f y * ψ y
      ∂(chartPulledWeightedMeasure (I := I) g α) := by
  rw [integral_euclideanChartMeasure g α (fun y => f y * ψ y)]
  simp only [smul_eq_mul, mul_assoc, densityOnEuclid]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[deprecated_arg hf₁ _hf₁ (since := "2026-12-15"),
  deprecated_arg hf₂ _hf₂ (since := "2026-12-15")]
theorem chartPushedRaw_aeEq_of_aeEq
    (g : SmoothRiemannianMetric I M) (α : M)
    {f₁ f₂ : M → ℝ} (_hf₁ : Measurable f₁) (_hf₂ : Measurable f₂)
    (h_ae : f₁ =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] f₂) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f₁ =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f₂ := by
  exact (ae_euclideanChartMeasure_iff g α).mpr
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_aeEq g α h_ae)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_density_ψ_eq_setIntegral
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support) F =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) y *
          ψ y ∂(volume : Measure EuclN) := by
  rw [chartPulledIntegralCLM_apply_of_ae_eq g α _ _ _ F (Filter.EventuallyEq.refl _ _)]
  refine integral_congr_ae ?_
  filter_upwards [chartWeightedPullback_coeFn_volume g α F] with y hy
  unfold chartPushedRawLpFromLp
  rw [hy, Function.comp_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem hasWeakPartialDeriv_chartPushedWeakPartialLp_on_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
       ) : EuclN → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  refine DeGiorgi.HasWeakPartialDeriv.of_forall_isCompact
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) α) ?_
  exact fun _ _ hV hK hVK hs =>
    hasWeakPartialDeriv_chartPushedWeakPartialLp_on_compact g α j u_h hV hK hVK hs

noncomputable def chartBilinearH1ComplDataOfLaplacianDomain
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart :=
    ((chartPushedLpFromLp (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h) :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  fChart :=
    ((chartPushedRawLpFromLp (I := I) (M := M) g α
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  weakPartial := fun i =>
    ((chartPushedWeakPartialLp (I := I) (M := M) g α i
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  u_chart_memLp_weighted :=
    Lp.memLp (chartPushedLpFromLp (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h))
  f_chart_memLp_weighted :=
    Lp.memLp (chartPushedRawLpFromLp (I := I) (M := M) g α
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))
  weak_partial_locally_memLp := fun i K hK hK_in =>
    chartPushedWeakPartialLp_locally_memLp (I := I) (M := M) g α i u_h hK hK_in
  weak_partial_isWeakPartial := fun i => by
    have h_base := hasWeakPartialDeriv_chartPushedWeakPartialLp_on_chartTarget
      (I := I) (M := M) g α i u_h
    intro φ hφ_smooth hφ_cs hφ_support
    have h_id := h_base φ hφ_smooth hφ_cs hφ_support
    have h_coeFn := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h)
    have h_meas : MeasurableSet
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α).measurableSet
    have h_w_abs : (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) ≪
        (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
      unfold chartPulledWeightedMeasure
      rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        from MeasureTheory.restrict_withDensity h_meas _]
      exact MeasureTheory.withDensity_absolutelyContinuous _ _
    have h_v_abs_w :
        (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) ≪
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
      intro A hA
      unfold chartPulledWeightedMeasure at hA
      rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        from MeasureTheory.restrict_withDensity h_meas _] at hA
      rw [MeasureTheory.withDensity_apply_eq_zero'
        (μ := (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_meas))] at hA
      rw [Measure.restrict_apply' h_meas]
      rw [Measure.restrict_apply' h_meas] at hA
      refine MeasureTheory.measure_mono_null ?_ hA
      intro y ⟨hy_A, hy_chart⟩
      refine ⟨⟨?_, hy_A⟩, hy_chart⟩
      have h_pos : 0 < densityOnEuclid (I := I) g α y :=
        densityOnEuclid_pos (I := I) g α hy_chart
      exact (ENNReal.ofReal_pos.mpr h_pos).ne'
    have h_coeFn_vol : ((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)) : EuclN → ℝ) =ᵐ[
          (volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) :=
      h_v_abs_w.ae_le h_coeFn
    have h_int_eq :
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          ((chartPushedLpFromLp (I := I) (M := M) g α
            (H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_coeFn_vol] with x hx
      rw [hx]
    change ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
        ((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) : EuclN → ℝ) x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        ((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) : EuclN → ℝ) x * φ x
    rw [h_int_eq]
    exact h_id
  variational_identity := by
    intro ψ hψ hψ_cs hψ_support
    have h_integralForm := laplacianDomain_variational_identity
      (I := I) (M := M) g α hu_h hψ hψ_cs hψ_support
    have h_partA := chartPulledIntegralCLM_density_ψ_eq_setIntegral
      (I := I) (M := M) g α hψ hψ_cs hψ_support
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h)
    rw [h_partA] at h_integralForm
    have h_u_chart_ae := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h)
    rw [setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) ψ] at h_integralForm
    have h_LHS_mass_eq :
        ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y * ψ y
          ∂(chartPulledWeightedMeasure (I := I) g α) =
        ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          ((chartPushedLpFromLp (I := I) (M := M) g α
            (H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) y * ψ y
          ∂(chartPulledWeightedMeasure (I := I) g α) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_u_chart_ae] with y hy
      rw [hy]
    rw [h_LHS_mass_eq] at h_integralForm
    rw [← setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      ((chartPushedLpFromLp (I := I) (M := M) g α
        (H1ComplToLp (I := I) (M := M) g u_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) ψ] at h_integralForm
    exact h_integralForm

lemma chartBilinearH1ComplData_of_laplacianDomain_u_chart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).uChart =
      ((chartPushedLpFromLp (I := I) (M := M) g α
        (H1ComplToLp (I := I) (M := M) g u_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

lemma chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).weakPartial i =
      ((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

lemma chartBilinearH1ComplData_of_laplacianDomain_f_chart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).fChart =
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

end LaplacianDomainChartData
end Laplacian
end Analysis
end DifferentialGeometry
