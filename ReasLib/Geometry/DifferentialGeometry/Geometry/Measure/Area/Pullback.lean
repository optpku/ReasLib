/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.Manifold
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-!
# Riemannian area under a change of target

A pullback preserves the density pointwise, including at points of
non-differentiability. The integral identity holds for every parametrization.
-/

noncomputable section

open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem riemannianAreaDensity_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (u : ℂ → M) (z : ℂ) :
    riemannianAreaDensity (Diffeomorph.pullbackMetricCross g Φ) u z =
      riemannianAreaDensity g (fun w ↦ Φ (u w)) z := by
  have h (v w : ℂ) := Diffeomorph.pullbackMetricCross_inner_mfderiv (K := 𝓘(ℝ, ℂ)) g Φ u z v w
  simp only [riemannianAreaDensity, tangentTwoJacobian]
  rw [h 1 1, h Complex.I Complex.I, h 1 Complex.I]

theorem riemannianArea_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (u : ℂ → M) (s : Set ℂ) :
    riemannianArea (Diffeomorph.pullbackMetricCross g Φ) u s =
      riemannianArea g (fun w ↦ Φ (u w)) s := by
  simp only [riemannianArea, riemannianAreaDensity_pullbackMetricCross]

theorem riemannianDiskAreaDensity_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (u : closedDisk → M) :
    riemannianDiskAreaDensity (Diffeomorph.pullbackMetricCross g Φ) u =
      riemannianDiskAreaDensity g (fun z ↦ Φ (u z)) :=
  funext (riemannianAreaDensity_pullbackMetricCross g Φ (diskExtension u))

theorem riemannianDiskArea_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (u : closedDisk → M) :
    riemannianDiskArea (Diffeomorph.pullbackMetricCross g Φ) u =
      riemannianDiskArea g (fun z ↦ Φ (u z)) := by
  exact riemannianArea_pullbackMetricCross g Φ (diskExtension u) _

end DifferentialGeometry.Geometry
