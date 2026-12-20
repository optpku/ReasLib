/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonVariation
import ReasLib.Geometry.DifferentialGeometry.Topology.StandardModel

open DifferentialGeometry.Topology (closedDisk diskBoundary)
open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem StandardModelCopy.compactSpace (c : StandardModelCopy I M F) [CompactSpace M] :
    CompactSpace c.Q :=
  c.equiv.toHomeomorph.compactSpace

end DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

theorem PlateauUpperComparison.of_minimizingDisk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hBoundary : I.Boundaryless] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [SigmaCompactSpace Q] {D : RealTimeInterval} {a b : ℝ}
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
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
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    PlateauUpperComparison W t₀ gamma u Phi hid := by
  classical
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hmin' : ∀ v : Geometry.DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤ Geometry.riemannianDiskArea (W.family.metric t₀) v.1.map := by
    intro v
    have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞
        (loopLift (gamma t₀).toContinuousLoop) := by
      have h := CurveMap.space_slice_contMDiffOn
        (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t₀ ht₀Icc
      rwa [contMDiffOn_univ] at h
    obtain ⟨vj, hvj, hlim⟩ := smooth_exact_disk_density
      (W.family.metric t₀) (regularLoopSlice (fun v => (gamma v).toContinuousLoop)
        hgamma t₀ ht₀Icc) hγtsmooth v
    exact ge_of_tendsto' hlim (fun j => hmin (vj j) (hvj j))
  exact PlateauUpperComparison.of_minimizingCompetitor W t₀ ht₀ gamma hgamma hctr u sigma
    htrace hconformal hharmonic hmin' Phi hPhi hid hboundary

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end
