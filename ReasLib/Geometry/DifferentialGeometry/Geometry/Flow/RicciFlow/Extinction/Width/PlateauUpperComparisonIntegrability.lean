/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonAttainment
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.DiskAreaMetricFirstVariation

noncomputable section

open DifferentialGeometry.Topology (closedDisk diskBoundary)

open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [hT2 : T2Space Q] [hCompact : CompactSpace Q] [hSigma : SigmaCompactSpace Q]
  [hBoundary : I.Boundaryless]

omit hSigma in
theorem SmoothDisk.integrableOn_diskExtension_metricVariationDensity
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {D : RealTimeInterval} {a b t₀ : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (ht₀ : t₀ ∈ Ico a b) (u : SmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal (W.family.metric t₀)) :
    IntegrableOn (Geometry.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
      (Metric.closedBall (0 : ℂ) 1) := by
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1, ht₀.2.le⟩)
  exact (SmoothDisk.hasDerivAt_diskArea_metricFamily_of_uniqueDiffWithinAt
    (hG := W.smooth) c u W.family.metric (Icc a b) hreg
    (uniqueDiffOn_Icc (ht₀.1.trans_lt ht₀.2) _ ⟨ht₀.1, ht₀.2.le⟩) hconf).1

omit hT2 hCompact hBoundary hSigma in
structure TransportedAreaFirstVariation {D : RealTimeInterval} {a b : ℝ}
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b) (u : SmoothDisk (I := I) (Q := Q))
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) : Prop where
  flux_integrable : IntervalIntegrable
    (u.boundaryFluxDensity (W.family.metric t₀)
      (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1
  hasDerivWithinAt : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
    (u.areaVariation W.family.metric (Icc a b) t₀ Phi hid) (Icc a b) t₀

omit hSigma in
theorem PlateauUpperComparison.of_firstVariation
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hmin : ∀ v : Geometry.DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤ Geometry.riemannianDiskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (V : TransportedAreaFirstVariation W t₀ ht₀ u Phi hid) :
    PlateauUpperComparison W t₀ gamma u Phi hid := by
  let c : Topology.StandardModelCopy I Q E :=
    Topology.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  exact PlateauUpperComparison.of_deriv W t₀ ht₀ gamma hgamma hctr u sigma htrace hmin
    Phi hid hboundary (SmoothDisk.integrableOn_diskExtension_metricVariationDensity c W ht₀ u hconformal)
    V.flux_integrable V.hasDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
