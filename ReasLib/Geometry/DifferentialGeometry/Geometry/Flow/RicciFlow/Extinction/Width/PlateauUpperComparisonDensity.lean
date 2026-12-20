/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonEndpoint
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonOneSidedDensity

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
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

def PlateauDiskDensity (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q) : Prop :=
  ∀ v : Geometry.DiskCompetitor g γ, ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
    (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
      Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map))

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensity_iff (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q) :
    PlateauDiskDensity (I := I) (Q := Q) g γ ↔
      ∀ v : Geometry.DiskCompetitor g γ, ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map)) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensity_areaUpperApproximation (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hd : PlateauDiskDensity (I := I) (Q := Q) g γ.toContinuousLoop) :
    ∀ v : Geometry.DiskCompetitor g γ.toContinuousLoop, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ w : SmoothDisk (I := I) (Q := Q),
        (∀ theta, w.map (diskBoundary theta) = γ.toContinuousLoop theta) ∧
          Geometry.riemannianDiskArea g w.map ≤ Geometry.riemannianDiskArea g v.1.map + epsilon :=
  diskCompetitor_areaUpperApproximation_of_density g γ hd

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem plateauDiskDensity_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q) :
    PlateauDiskDensity (I := I) (Q := Q) g γ := by
  intro v
  let q : Q := Classical.arbitrary Q
  refine ⟨fun _ => SmoothDisk.const (I := I) (Q := Q) q, ?_, ?_⟩
  · intro j theta
    exact Subsingleton.elim _ _
  · have hv : Geometry.riemannianDiskArea g v.1.map = 0 := by
      have hmap : v.1.map = fun _ : closedDisk => q := funext fun z => Subsingleton.elim _ _
      rw [hmap, Geometry.riemannianDiskArea_const]
    have hw : Geometry.riemannianDiskArea g ((SmoothDisk.const (I := I) (Q := Q) q).map) = 0 := by
      have hmap : (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : closedDisk → Q) =
          fun _ : closedDisk => q := rfl
      rw [hmap, Geometry.riemannianDiskArea_const]
    simpa only [hw, hv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
