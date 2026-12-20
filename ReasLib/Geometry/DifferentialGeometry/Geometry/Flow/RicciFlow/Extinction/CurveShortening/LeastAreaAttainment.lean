/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.MinimalDiskAreaVariation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Plateau

noncomputable section

open DifferentialGeometry.Topology (diskBoundary)

open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

theorem diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : ContinuousMap.Nullhomotopic γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (σ : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ θ : Surgery.Topology.Circle,
      u.map (diskBoundary θ) = γ.toContinuousLoop (σ.map θ))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ θ : Surgery.Topology.Circle, v.map (diskBoundary θ) = γ.toContinuousLoop θ) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.map)
    (hdensity : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → Width.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (diskBoundary θ) = γ.toContinuousLoop θ) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop
            (𝓝 (Geometry.riemannianDiskArea g v.1.map))) :
    Geometry.riemannianDiskArea g u.map =
      Geometry.leastSpanningArea g γ.toContinuousLoop := by
  apply le_antisymm
  · apply le_csInf (Width.competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    intro a ha
    obtain ⟨v, rfl⟩ := (Geometry.mem_spanningDiskAreas_iff _ _).mp ha
    obtain ⟨w, htracew, hlim⟩ := hdensity v
    exact ge_of_tendsto' hlim (fun j => hmin (w j) (htracew j))
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ θ, ulip.map (diskBoundary θ) =
        γ.toContinuousLoop (σ.map θ) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := Geometry.DiskCompetitor.leastSpanningArea_le v
    simpa only [hv, hulip] using hle

theorem exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : ContinuousMap.Nullhomotopic γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (σ : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ θ : Surgery.Topology.Circle,
      u.map (diskBoundary θ) = γ.toContinuousLoop (σ.map θ))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ θ : Surgery.Topology.Circle, v.map (diskBoundary θ) = γ.toContinuousLoop θ) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.map)
    (hdensity : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → Width.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (diskBoundary θ) = γ.toContinuousLoop θ) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop
            (𝓝 (Geometry.riemannianDiskArea g v.1.map))) :
    ∃ w : Geometry.DiskCompetitor g γ.toContinuousLoop,
      Geometry.riemannianDiskArea g w.1.map =
        Geometry.leastSpanningArea g γ.toContinuousLoop := by
  have hA := diskArea_eq_leastArea_of_minimizingSmoothDisk g γ hγ hctr u σ htrace hmin hdensity
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ θ, ulip.map (diskBoundary θ) =
      γ.toContinuousLoop (σ.map θ) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ σ ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

theorem exists_diskCompetitor_diskArea_eq_loopFamilyLeastArea
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → DifferentialGeometry.Topology.freeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, ContinuousMap.Nullhomotopic (γ t))
    (hslice : ∀ t ∈ Ico a b, ∃ (u : Width.SmoothDisk (I := I) (Q := M))
        (σ : Width.SmoothWeaklyMonotoneCircleMap),
      (∀ θ : Surgery.Topology.Circle, u.map (diskBoundary θ) = γ t (σ.map θ)) ∧
      ∀ v : Width.SmoothDisk (I := I) (Q := M),
        (∀ θ : Surgery.Topology.Circle, v.map (diskBoundary θ) = γ t θ) →
          Geometry.riemannianDiskArea (B.family.metric t) u.map ≤
            Geometry.riemannianDiskArea (B.family.metric t) v.map)
    (hdensity : ∀ t ∈ Ico a b, ∀ v : Geometry.DiskCompetitor (B.family.metric t) (γ t),
      ∃ w : ℕ → Width.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (diskBoundary θ) = γ t θ) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea (B.family.metric t) (w j).map) atTop
            (𝓝 (Geometry.riemannianDiskArea (B.family.metric t) v.1.map))) :
    ∀ t ∈ Ico a b, ∃ u : Geometry.DiskCompetitor (B.family.metric t) (γ t),
      Geometry.riemannianDiskArea (B.family.metric t) u.1.map = leastSpanningAreaAlong B.family.metric γ t := by
  intro t ht
  have htIcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨u, σ, htrace, hmin⟩ := hslice t ht
  have hγt := (curveOfLoopFamily γ).smooth_slice hγ htIcc
  obtain ⟨w, hw⟩ := exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g := B.family.metric t) (γ := regularLoopSlice γ hγ t htIcc) hγt
    (hctr t htIcc) u σ htrace hmin (hdensity t ht)
  refine ⟨w, ?_⟩
  rw [loopFamilyLeastArea_eq_regularLeastAreaSlice B.family.metric γ hγ hctr t htIcc]
  exact hw

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
