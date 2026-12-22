/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import ReasLib.Geometry.DifferentialGeometry.Topology.Covering.Smooth.Manifold
import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

open Set Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem proj_localDiffeo :
    IsLocalDiffeomorph I I ∞
      (proj : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M) := by
  rw [isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ]
  refine DifferentialGeometry.Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty isOpen_univ
    (proj_contMDiff (I := I) (M := M)).contMDiffOn ?_
  intro x _
  have hderiv := (hasMFDerivAt_proj (I := I) (M := M) x).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at hderiv
  have hat :
      HasFDerivAt
        (writtenInExtChartAt I I x
          (proj : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M))
        (ContinuousLinearMap.id ℝ E) (extChartAt I x x) :=
    hderiv.hasFDerivAt_of_univ
  rw [hat.fderiv]
  change (ContinuousLinearMap.id ℝ E).IsInvertible
  exact ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.refl ℝ E)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- A smooth parametrization of the universal cover projects to a local diffeomorphism. -/
theorem proj_comp_localDiffeo (e : N ≃ₘ⟮J, I⟯ UniversalCover M) :
    IsLocalDiffeomorph J I ∞ (fun x : N => proj (e x)) :=
  isLocalDiffeomorph_comp (proj_localDiffeo (I := I) (M := M)) e.isLocalDiffeomorph

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry
