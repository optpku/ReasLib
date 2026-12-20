/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Completeness.Basic

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N]

namespace RiemannianMetricComplete

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem pullbackCross
    [SigmaCompactSpace M] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hg : RiemannianMetricComplete (I := J) g) :
    RiemannianMetricComplete (I := I)
      (Diffeomorph.pullbackMetricCross g Φ) := by
  let : IsManifold I 1 M := IsManifold.of_le
    (I := I) (M := M) (n := ∞) (by norm_num)
  let : IsManifold J 1 N := IsManifold.of_le
    (I := J) (M := N) (n := ∞) (by norm_num)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace J N
  let : T3Space M := inferInstance
  let : T3Space N := inferInstance
  refine ⟨?_⟩
  let h := Diffeomorph.pullbackMetricCross g Φ
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : RiemannianBundle (fun x : N => TangentSpace J x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric J N
  let e : M ≃ᵢ N :=
    { toEquiv := Φ.toEquiv
      isometry_toFun := by
        intro x y
        change riemannianEDistOf (I := J) g (Φ x) (Φ y) =
          riemannianEDistOf (I := I) h x y
        exact (riemannianEDistOf_pullbackMetricCross g Φ x y).symm }
  exact e.completeSpace_iff.mpr hg.complete

end RiemannianMetricComplete

end DifferentialGeometry
