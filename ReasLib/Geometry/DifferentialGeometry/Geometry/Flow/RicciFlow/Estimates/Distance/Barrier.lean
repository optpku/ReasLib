/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.CalabiSupport

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
  (RealTimeInterval metricRicciAt ricciTensor vec2)
open scoped Manifold ContDiff Topology Bundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

namespace DistanceBarrier

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_scaled_distance_support_of_ricci_bound
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (O : M)
    {T t Λ : Real}
    (hT : 0 < T)
    (hreg : Set.Ioc 0 T ⊆ D.regular)
    (hΛ : 0 ≤ Λ)
    (hricQuad : ∀ s ∈ Set.Icc 0 T, ∀ y : M,
      ∀ v : TangentSpace I y,
        |ricciTensor (I := I) (S.base.metric s) y v v| ≤
          Λ * (S.base.metric s).inner y v v)
    (hcomplete_t :
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (ht : t ∈ Set.Icc 0 T)
    (htpos : 0 < t)
    (x : M)
    (hfinite :
      riemannianEDistOf (I := I) (S.base.metric t) O x ≠ ⊤)
    (hOx : O ≠ x) :
    Nonempty
      (ScaledDistanceSupport (I := I) S O T t x
        (Module.finrank Real E : Real) Λ
        (riemannianEDistOf
          (I := I) (S.base.metric t) O x).toReal) := by
  exact exists_scaled_distance_support_at_time S hS O hT hreg hΛ
    (hricQuad t ht) hcomplete_t ht htpos x hfinite hOx

end DistanceBarrier

end DifferentialGeometry.PDE.RicciFlow

end
