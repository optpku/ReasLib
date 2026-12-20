/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.DiffeomorphismTransport
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge

noncomputable section

open DifferentialGeometry.Topology (diskBoundary)

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width
open Surgery.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space Q] [T2Space A]

theorem exists_spanning_disk_of_postcomposeDiffeomorph
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (gamma : DifferentialGeometry.Topology.freeLoop Q) (v : Geometry.LipschitzDisk g)
    (htrace : ∀ theta, v.map (diskBoundary theta) = gamma theta) :
    ∃ w : Geometry.DiskCompetitor (Diffeomorph.pullbackMetricCross g Φ.symm)
        ((⟨Φ, Φ.continuous⟩ : C(Q, A)).comp gamma),
      (∀ z, w.1.map z = Φ (v.map z)) ∧
      w.1.map ∈ Geometry.spanningDiskCompetitors (Diffeomorph.pullbackMetricCross g Φ.symm)
        ((⟨Φ, Φ.continuous⟩ : C(Q, A)).comp gamma) ∧
      Geometry.riemannianDiskArea (Diffeomorph.pullbackMetricCross g Φ.symm) w.1.map = Geometry.riemannianDiskArea g v.map := by
  have hf : ∀ x y : Q, riemannianEDistOf (Diffeomorph.pullbackMetricCross g Φ.symm)
      (Φ x) (Φ y) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
    simp only [Diffeomorph.symm_apply_apply, one_mul, le_refl]
  let w : Geometry.DiskCompetitor (Diffeomorph.pullbackMetricCross g Φ.symm)
      ((⟨Φ, Φ.continuous⟩ : C(Q, A)).comp gamma) :=
    Geometry.DiskCompetitor.postcompose g _ ⟨Φ, Φ.continuous⟩ 1 hf gamma ⟨v, htrace⟩
  refine ⟨w, fun z => rfl, w.mem, ?_⟩
  rw [Geometry.riemannianDiskArea_pullbackMetricCross]
  congr 1
  funext z
  exact Φ.symm_apply_apply (v.map z)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
