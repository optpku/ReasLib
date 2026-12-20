/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.Pullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskMetricIntegral
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Pullback
import ReasLib.Geometry.DifferentialGeometry.Topology.StandardModel

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [hBoundary : I.Boundaryless]

variable {D : RealTimeInterval} {t₀ : ℝ}

omit [T2Space Q] hBoundary in
theorem hasDerivAt_integral_riemannianAreaDensity_metricFamily
    (c : Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {g : ℝ → SmoothRiemannianMetric I Q} {hG : MetricFamilySmoothOn D g}
    (ht₀ : D.regular ∈ 𝓝 t₀)
    {U : ℂ → Q} {s : Set ℂ} (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U s)
    (hDs : Metric.closedBall (0 : ℂ) 1 ⊆ s) :
    let K : ℂ → ℝ := fun z =>
      ((deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) t₀) +
        (deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) t₀)) / 2
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
          (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
            (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) →
    IntegrableOn K (Metric.closedBall (0 : ℂ) 1) ∧
      HasDerivAt (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1,
          riemannianAreaDensity (g t) U z)
        (∫ z in Metric.closedBall (0 : ℂ) 1, K z) t₀ := by
  intro K hconf
  let φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    fun t => Diffeomorph.pullbackMetricCross (g t) φ.symm
  let U' : ℂ → c.Q := fun z => φ (U z)
  have hg' : MetricFamilySmoothOn D g' :=
    MetricFamilySmoothOn.of_pullback hG g' (fun x => φ.symm x) φ.symm.contMDiff
      (fun t x v w => Diffeomorph.pullbackMetricCross_inner (g t) φ.symm x v w)
  have hU'sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U' s :=
    φ.contMDiff.comp_contMDiffOn hU
  let u' : C(Metric.closedBall (0 : ℂ) 1, c.Q) :=
    ⟨fun z => U' (z : ℂ), (hU'sm.mono hDs).continuousOn.domRestrict⟩
  have hExt : SmoothDiskExtension (u := u') U' := ⟨fun _ => rfl, s, hs, hDs, hU'sm⟩
  have hpair (z : ℂ) (r : ℝ) (v w : ℂ) :
      (g' r).inner (U' z) (diskMapPartial U' z v) (diskMapPartial U' z w) =
        (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) (mfderiv 𝓘(ℝ, ℂ) I U z w) := by
    refine (Diffeomorph.pullbackMetricCross_inner_mfderiv
      (K := 𝓘(ℝ, ℂ)) (g r) φ.symm U' z v w).trans ?_
    exact congrArg (fun W : ℂ → Q ↦ (g r).inner (W z)
      (mfderiv 𝓘(ℝ, ℂ) I W z v) (mfderiv 𝓘(ℝ, ℂ) I W z w))
      (show (fun y ↦ φ.symm (U' y)) = U from funext fun y ↦ φ.symm_apply_apply (U y))
  have hconf' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (g' t₀) U' z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hconf z hz
    have h1' := hpair z t₀ 1 Complex.I
    have h2' := hpair z t₀ 1 1
    have h3' := hpair z t₀ Complex.I Complex.I
    rw [diskMapPartial, diskMapPartial] at h1'
    exact ⟨h1'.trans h1, (h2'.trans h2).trans h3'.symm⟩
  obtain ⟨hint', hderiv'⟩ :=
    SmoothDiskExtension.hasDerivAt_area_metric (u := u') (U := U') hExt hg' ht₀ hconf'
  have hpoint : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      diskMapMetricVariationDensity g' t₀ U' z = K z := by
    intro z _
    have h1 : (fun r : ℝ => (g' r).inner (U' z) (diskMapPartial U' z 1) (diskMapPartial U' z 1)) =
        (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) := funext fun r => hpair z r 1 1
    have h2 : (fun r : ℝ => (g' r).inner (U' z) (diskMapPartial U' z Complex.I)
        (diskMapPartial U' z Complex.I)) =
        (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) := funext fun r => hpair z r Complex.I Complex.I
    rw [diskMapMetricVariationDensity, h1, h2]
  have hInt : IntegrableOn K (Metric.closedBall (0 : ℂ) 1) := by
    refine hint'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hpoint z hz
  refine ⟨hInt, ?_⟩
  have hfun : (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1,
      riemannianAreaDensity (g t) U z) =
      (fun t : ℝ => riemannianDiskArea (g' t) u') := by
    funext t
    rw [riemannianDiskArea_eq_of_extension (g' t) u' U' hExt.1, riemannianArea]
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [riemannianAreaDensity_pullbackMetricCross (g t) φ.symm U' z]
    congr 1
    funext w
    simp only [U']
    exact (φ.symm_apply_apply (U w)).symm
  have hIntEq : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, K z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hpoint z hz
  rw [hIntEq, ← hfun] at hderiv'
  exact hderiv'

end DifferentialGeometry.Geometry
