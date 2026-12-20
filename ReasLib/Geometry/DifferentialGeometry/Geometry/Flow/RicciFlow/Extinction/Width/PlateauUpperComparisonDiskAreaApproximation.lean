/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonOneSidedDensity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonEndpoint
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonDensity

noncomputable section

open DifferentialGeometry.Topology (diskBoundary)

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
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

def PlateauDiskDensityAreaUpperApproximation (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) : Prop :=
  ∀ v : Geometry.DiskCompetitor g γ, ∀ epsilon : ℝ, 0 < epsilon →
    ∃ w : SmoothDisk (I := I) (Q := Q),
      (∀ theta, w.map (diskBoundary theta) = γ theta) ∧
        Geometry.riemannianDiskArea g w.map ≤ Geometry.riemannianDiskArea g v.1.map + epsilon

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensityAreaUpperApproximation_of_density
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hdensity : ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ.toContinuousLoop theta) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map))) :
    PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop :=
  diskCompetitor_areaUpperApproximation_of_density g γ hdensity

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensityAreaUpperApproximation_of_plateauDiskDensity
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (h : PlateauDiskDensity (I := I) (Q := Q) g γ.toContinuousLoop) :
    PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop :=
  plateauDiskDensityAreaUpperApproximation_of_density g γ
    ((plateauDiskDensity_iff (I := I) (Q := Q) g γ.toContinuousLoop).mp h)

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_le_of_minimizingSmoothDisk_of_plateauDiskDensityAreaUpperApproximation
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ.toContinuousLoop theta) →
        Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.map)
    (hupper : PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop) :
    ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop, Geometry.riemannianDiskArea g u.map ≤ Geometry.riemannianDiskArea g v.1.map :=
  diskArea_le_of_minimizingSmoothDisk_of_areaUpperApproximation g γ u hmin hupper

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensityAreaUpperApproximation_of_constant
    (g : SmoothRiemannianMetric I Q) (q : Q) :
    PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g (DifferentialGeometry.Topology.FreeLoop.constants q) := by
  intro v epsilon hepsilon
  refine ⟨SmoothDisk.const (I := I) (Q := Q) q, ?_, ?_⟩
  · intro theta
    rfl
  · have hle : Geometry.riemannianDiskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) ≤
        Geometry.riemannianDiskArea g v.1.map :=
      diskArea_const_le_diskCompetitor g q v
    linarith

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
