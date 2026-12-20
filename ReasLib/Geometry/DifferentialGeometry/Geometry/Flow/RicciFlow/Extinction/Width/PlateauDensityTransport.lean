/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonDensity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback

noncomputable section

open DifferentialGeometry.Topology (closedDisk diskBoundary)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H' Q'] [IsManifold I' ∞ Q']
  [T2Space Q'] [T2Space Q]

theorem plateauDiskDensity_of_diffeomorph (g : SmoothRiemannianMetric I Q)
    (Φ : Q ≃ₘ⟮I, I'⟯ Q') (γ : DifferentialGeometry.Topology.freeLoop Q)
    (h : PlateauDiskDensity (I := I') (Q := Q')
      (Diffeomorph.pullbackMetricCross g Φ.symm)
      ((⟨fun q => Φ q, Φ.continuous⟩ : C(Q, Q')).comp γ)) :
    PlateauDiskDensity (I := I) (Q := Q) g γ := by
  have hf : ∀ x y : Q, riemannianEDistOf (Diffeomorph.pullbackMetricCross g Φ.symm)
      (Φ x) (Φ y) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y := by
    intro x y
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
    simp only [Diffeomorph.symm_apply_apply, ENNReal.coe_one, one_mul, le_refl]
  intro v
  let v' : Geometry.DiskCompetitor (Diffeomorph.pullbackMetricCross g Φ.symm)
      ((⟨fun q => Φ q, Φ.continuous⟩ : C(Q, Q')).comp γ) :=
    Geometry.DiskCompetitor.postcompose g (Diffeomorph.pullbackMetricCross g Φ.symm)
      ⟨fun q => Φ q, Φ.continuous⟩ 1 hf γ v
  obtain ⟨w, hw, ht⟩ := h v'
  have hv'map : ⇑v'.1.map = fun z : closedDisk => Φ (v.1.map z) := rfl
  have hlim : Geometry.riemannianDiskArea (Diffeomorph.pullbackMetricCross g Φ.symm) (⇑v'.1.map) =
      Geometry.riemannianDiskArea g (⇑v.1.map) := by
    rw [hv'map, Geometry.riemannianDiskArea_pullbackMetricCross g Φ.symm (fun z : closedDisk => Φ (v.1.map z))]
    congr 1
    funext z
    exact Φ.symm_apply_apply (v.1.map z)
  refine ⟨fun j => (w j).compDiffeomorph Φ.symm, ?_, ?_⟩
  · intro j θ
    rw [SmoothDisk.comp_diffeomorph_map, hw j θ]
    simp
  · have hfun : (fun j => Geometry.riemannianDiskArea g (⇑((w j).compDiffeomorph Φ.symm).map)) =
        fun j => Geometry.riemannianDiskArea (Diffeomorph.pullbackMetricCross g Φ.symm) (⇑(w j).map) := by
      funext j
      exact (Geometry.riemannianDiskArea_pullbackMetricCross g Φ.symm (⇑(w j).map)).symm
    rw [hfun, ← hlim]
    exact ht

theorem plateauDiskDensity_of_standardModelCopy
    (c : Geometry.Topology.StandardModelCopy I Q E) (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q)
    (h : PlateauDiskDensity (I := 𝓘(ℝ, E)) (Q := c.Q)
      (Diffeomorph.pullbackMetricCross g c.equiv.symm)
      ((⟨fun q => c.equiv q, c.equiv.continuous⟩ : C(Q, c.Q)).comp γ)) :
    PlateauDiskDensity (I := I) (Q := Q) g γ :=
  plateauDiskDensity_of_diffeomorph g c.equiv γ h

theorem smooth_exact_disk_density_of_standardModelCopy
    (c : Geometry.Topology.StandardModelCopy I Q E)
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (h : PlateauDiskDensity (I := 𝓘(ℝ, E)) (Q := c.Q)
      (Diffeomorph.pullbackMetricCross g c.equiv.symm)
      ((⟨fun q => c.equiv q, c.equiv.continuous⟩ : C(Q, c.Q)).comp γ.toContinuousLoop))
    (v : Geometry.DiskCompetitor g γ.toContinuousLoop) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
      Filter.Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) Filter.atTop (𝓝 (Geometry.riemannianDiskArea g v.1.map)) :=
  plateauDiskDensity_of_standardModelCopy c g γ.toContinuousLoop h v

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
