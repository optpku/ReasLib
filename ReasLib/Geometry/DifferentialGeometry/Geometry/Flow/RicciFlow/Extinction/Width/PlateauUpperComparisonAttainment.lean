/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonReduction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge

noncomputable section

open DifferentialGeometry.Topology (closedDisk diskBoundary)

open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

section SmoothDiskTrace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem contMDiff_of_exists_smoothDisk_trace
    (u : SmoothDisk (I := 𝓘(ℝ, F)) (Q := N)) (γ : DifferentialGeometry.Topology.freeLoop N)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ θ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun t : ℝ => γ (t : Surgery.Topology.Circle)) := by
  have h := (SmoothDisk.diskSmoothUpToBoundary u).trace
  exact h.congr (fun t => (htrace (t : Surgery.Topology.Circle)).symm)

end SmoothDiskTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_le_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.map)
    (hdensity : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map))) :
    ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop, Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.1.map := by
  intro v
  obtain ⟨w, htracew, hlim⟩ := hdensity v
  exact ge_of_tendsto' hlim (fun j => hmin (w j) (htracew j))

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : ContinuousMap.Nullhomotopic γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.1.map) :
    Geometry.riemannianDiskArea g u.map = Geometry.leastSpanningArea g γ.toContinuousLoop := by
  apply le_antisymm
  · apply le_csInf (competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    intro a ha
    obtain ⟨v, rfl⟩ := (Geometry.mem_spanningDiskAreas_iff _ _).mp ha
    exact hmin v
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := Geometry.DiskCompetitor.leastSpanningArea_le v
    simpa only [hv, hulip] using hle

omit hSigma in
theorem exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : ContinuousMap.Nullhomotopic γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.1.map) :
    ∃ w : Geometry.DiskCompetitor g γ.toContinuousLoop,
      Geometry.riemannianDiskArea g w.1.map = Geometry.leastSpanningArea g γ.toContinuousLoop := by
  have hA := diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace hmin
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : ContinuousMap.Nullhomotopic γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.map)
    (hdensity : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map))) :
    Geometry.riemannianDiskArea g u.map = Geometry.leastSpanningArea g γ.toContinuousLoop :=
  diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace
    (diskArea_le_of_minimizingSmoothDisk_of_density g γ u hmin hdensity)

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_const_le_diskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q)
    (v : Geometry.DiskCompetitor g (DifferentialGeometry.Topology.FreeLoop.constants q)) :
    Geometry.riemannianDiskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) ≤ Geometry.riemannianDiskArea g v.1.map := by
  rw [show (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : closedDisk → Q) = (fun _ : closedDisk => q)
    from rfl, Geometry.riemannianDiskArea_const]
  exact Geometry.riemannianDiskArea_nonneg g v.1.map

variable {D : RealTimeInterval} {a b : ℝ}

omit hSigma in
theorem transportedArea_at_base_eq_loopFamilyLeastArea_of_minimizingDiskCompetitor
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) =
      (gamma t₀).toContinuousLoop (sigma.map theta))
    (hmin : ∀ v : Geometry.DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤ Geometry.riemannianDiskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) :
    leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
      u.transportedArea W.family.metric Phi t₀ := by
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift (gamma t₀).toContinuousLoop) := by
    have h := CurveMap.space_slice_contMDiffOn
      (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t₀ ht₀Icc
    rwa [contMDiffOn_univ] at h
  let γt : RegularLoop I Q :=
    regularLoopSlice (fun v => (gamma v).toContinuousLoop) hgamma t₀ ht₀Icc
  have hatt := diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g := W.family.metric t₀) (γ := γt) hγtsmooth hctr u sigma htrace hmin
  have htrans : u.transportedArea W.family.metric Phi t₀ =
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map := by
    rw [SmoothDisk.transportedArea]
    congr 1
    funext z
    exact hid (u.map z)
  rw [htrans]
  exact hatt.symm

omit hSigma in
theorem PlateauUpperComparison.of_deriv
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hmin : ∀ v : Geometry.DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      Geometry.riemannianDiskArea (W.family.metric t₀) u.map ≤ Geometry.riemannianDiskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (hintDensity : IntegrableOn
      (Geometry.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
      (Metric.closedBall (0 : ℂ) 1))
    (hintFlux : IntervalIntegrable
      (u.boundaryFluxDensity (W.family.metric t₀)
        (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1)
    (hderiv : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
      ((1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          Geometry.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
      (Icc a b) t₀) :
    PlateauUpperComparison W t₀ gamma u Phi hid := by
  refine ⟨hintDensity, hintFlux, ?_, ?_, hderiv⟩
  · intro t ht
    exact loopFamilyLeastArea_transportedArea_le W t₀ gamma hgamma u sigma htrace Phi
      (fun t ht theta => hboundary t ht theta) t ht
  · exact transportedArea_at_base_eq_loopFamilyLeastArea_of_minimizingDiskCompetitor W t₀ ht₀
      gamma hgamma hctr u sigma htrace hmin Phi hid

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
