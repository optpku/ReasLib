/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.SmoothExtension
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem continuousAt_lPhaseState_of_contMDiffAt_one
    {alpha : ℝ → M} {b : ℝ}
    (hC1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 alpha b) :
    ContinuousAt (fun r : ℝ =>
      (chartCurve (I := I) (alpha b) alpha r,
        chartRepAtBase (I := I) (alpha b) alpha
          (fun t => lVelocity (I := I) alpha t) r)) b := by
  have hchart : ContDiffAt ℝ 1 (chartCurve (I := I) (alpha b) alpha) b := by
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt (I := I) (x := alpha b)).comp b hC1)
  have hsrc : ∀ᶠ r in 𝓝 b, alpha r ∈ (chartAt H (alpha b)).source :=
    hC1.continuousAt.eventually
      ((chartAt H (alpha b)).open_source.mem_nhds (mem_chart_source H (alpha b)))
  have hC1' : ∀ᶠ r in 𝓝 b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 alpha r :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hC1
  have heq : chartRepAtBase (I := I) (alpha b) alpha
      (fun t => lVelocity (I := I) alpha t) =ᶠ[𝓝 b]
        (fun r => fderiv ℝ (chartCurve (I := I) (alpha b) alpha) r (1 : ℝ)) := by
    filter_upwards [hsrc, hC1'] with r hr hCr
    exact DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (hCr.mdifferentiableAt (by norm_num)) (alpha b) hr
  have hderiv : ContinuousAt
      (fun r => fderiv ℝ (chartCurve (I := I) (alpha b) alpha) r (1 : ℝ)) b :=
    (hchart.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact hchart.continuousAt.prodMk (hderiv.congr_of_eventuallyEq heq)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lRegularizedGeodesic_smooth_tail_on_Ioo_of_contMDiffAt_one
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) {alpha : ℝ → M} {lo b : ℝ} (hb : lo < b)
    (hC1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 alpha b)
    (hregb : T - b ^ 2 ∈ D.regular)
    (halpha : IsLRegularizedGeodesicOn S T alpha (Ioo lo b)) :
    ∃ c ∈ Ioo lo b, ∃ U : Set ℝ, IsOpen U ∧ Icc c b ⊆ U ∧
      ∃ beta : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ beta U ∧
        IsLRegularizedGeodesicOn S T beta U ∧ EqOn beta alpha (Icc c b) ∧
        lVelocity (I := I) beta b = lVelocity (I := I) alpha b :=
  _root_.DifferentialGeometry.PDE.RicciFlow.Perelman.exists_lRegularizedGeodesic_smooth_tail_Ioo_of_contMDiffAt_one S hS T hb hC1 hregb halpha

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
