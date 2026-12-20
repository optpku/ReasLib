/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonReduction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauMorreyFrontier
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauDensityTransport
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauDiskDensityEquivalence
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.InteriorConstDiskWitness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.ConformalDiskFromMorrey

noncomputable section

open DifferentialGeometry.Topology (closedDisk diskBoundary)

open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem smooth_disk_exact_density_iff_plateau_disk_density (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q) :
    (∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
        ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
          (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
            Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map))) ↔
      PlateauDiskDensity (I := I) (Q := Q) g γ.toContinuousLoop :=
  Iff.rfl

section StandardModelDensity

variable [FiniteDimensional ℝ E]

theorem smooth_exact_disk_density_of_smooth_disk_area_density
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E)
    [T2Space Q]
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (h : Geometry.SmoothDiskAreaDensity (E := E)
      (Diffeomorph.pullbackMetricCross g c.equiv.symm)
      ((⟨fun q => c.equiv q, c.equiv.continuous⟩ : C(Q, c.Q)).comp γ.toContinuousLoop)) :
    ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map)) :=
  smooth_exact_disk_density_of_standardModelCopy c g γ
    (plateauDiskDensity_of_smoothDiskAreaDensity _ _ h)

omit [FiniteDimensional ℝ E] in
theorem smooth_disk_exact_density_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q) :
    ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map)) :=
  (smooth_disk_exact_density_iff_plateau_disk_density g γ).mpr
    (plateauDiskDensity_of_subsingleton g γ.toContinuousLoop)

end StandardModelDensity

theorem rfs_plateau_upper_comparison_of_plateau_disk_density_and_first_variation
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q]
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t₀ theta) →
        Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤ Geometry.riemannianDiskArea (W.family.metric t₀) v.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (hdensity : PlateauDiskDensity (I := I) (Q := Q) (W.family.metric t₀)
      (gamma t₀).toContinuousLoop)
    (V : TransportedAreaFirstVariation W t₀ ht₀ u Phi hid) :
    let Vv := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, Geometry.diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) Vv
    IntegrableOn (Geometry.diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) Vv) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  have hmin' : ∀ v : Geometry.DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤
        Geometry.riemannianDiskArea (W.family.metric t₀) v.1.map := by
    intro v
    obtain ⟨w, hw, hlim⟩ := hdensity v
    exact ge_of_tendsto hlim (Eventually.of_forall fun j => hmin (w j) (hw j))
  let F : PlateauSpanningFrontier (W.family.metric t₀) (gamma t₀).toContinuousLoop :=
    ⟨u, sigma, htrace, hconformal, hharmonic, hmin'⟩
  have C := rfs_plateau_upper_comparison_of_frontiers W t₀ ht₀ gamma hgamma hemb himm hctr
    F Phi hPhi hid hboundary V
  exact ⟨C.metric_integrable, C.flux_integrable, C.area_le, C.contact,
    C.hasDerivWithinAt, C.slope_le ht₀⟩

theorem transported_area_first_variation_of_isOpen_isotopy
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q]
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (u : SmoothDisk (I := I) (Q := Q)) (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (T : Set ℝ) (hTopen : IsOpen T) (hTsub : Icc a b ⊆ T)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ T))
    (hid : ∀ q, Phi t₀ q = q) :
    TransportedAreaFirstVariation W t₀ ⟨ht₀.1.le, ht₀.2⟩ u Phi hid := by
  classical
  let c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E :=
    DifferentialGeometry.Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q :=
    DifferentialGeometry.Geometry.Topology.StandardModelCopy.compactSpace c
  have hIcc : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds_iff.mpr ht₀
  have ht₀T : t₀ ∈ T := hTsub ⟨ht₀.1.le, ht₀.2.le⟩
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1.le, ht₀.2.le⟩)
  obtain ⟨-, hFluxT, hDerivT⟩ :=
    SmoothDisk.hasDerivAt_transportedArea_isotopy_flux c W.smooth hreg u hconformal hharmonic
      hTopen ht₀T Phi hPhi hid
  have hvel : u.isotopyVelocity Phi (Icc a b) t₀ hid =
      u.isotopyVelocity Phi T t₀ hid := by
    funext z
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1 =
      mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) T t₀ 1
    rw [mfderivWithin_of_mem_nhds hIcc,
      mfderivWithin_of_mem_nhds (hTopen.mem_nhds ht₀T)]
  have hdensInt : (∫ z in Metric.closedBall (0 : ℂ) 1,
        Geometry.diskExtension (u.metricVariationDensity W.family.metric T t₀) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        Geometry.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z := by
    refine setIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
    rw [Geometry.diskExtension_of_mem _ hz, Geometry.diskExtension_of_mem _ hz]
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds (hTopen.mem_nhds ht₀T),
        derivWithin_of_mem_nhds (hTopen.mem_nhds ht₀T),
        derivWithin_of_mem_nhds hIcc, derivWithin_of_mem_nhds hIcc]
    · rfl
  refine ⟨?_, ?_⟩
  · rw [hvel]
    exact hFluxT
  · have hb : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          Geometry.diskExtension (u.metricVariationDensity W.family.metric T t₀) z) -
          u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi T t₀ hid))
        (Icc a b) t₀ := hDerivT.hasDerivWithinAt
    convert hb using 1
    rw [SmoothDisk.areaVariation, hdensInt, hvel]

theorem classical_plateau_morrey_iff_has_conformal_minimizing_interior_disk
    [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q) :
    (∃ u : InteriorSmoothDisk (I := I) (Q := Q),
      u.IsConformal g ∧ u.IsHarmonic g ∧
      IsSignedWeaklyMonotoneTrace u.map γ.toContinuousLoop ∧
      IntegrableOn (Geometry.riemannianDiskAreaDensity g u.map) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ w : Geometry.LipschitzDisk g, (∀ theta, w.map (diskBoundary theta) = γ theta) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g w.map) ∧
      ∀ w : SmoothDisk (I := I) (Q := Q), (∀ theta, w.map (diskBoundary theta) = γ theta) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g w.map) ↔
      HasConformalMinimizingInteriorDisk (I := I) (Q := Q) g γ :=
  Iff.rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
