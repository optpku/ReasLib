/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import ReasLib.Geometry.DifferentialGeometry.Topology.Covering.SemilocallySimplyConnected

/-! # Local connectedness properties of a pointed flow

These facts concern the underlying manifold. They do not require the flow to be
ancient or the model space to have dimension three. Each application chooses
which facts to enable in its own section.
-/

set_option autoImplicit false

namespace DifferentialGeometry.CheegerGromovCompactness.PointedFlowData

open DifferentialGeometry.Geometry.Riemannian.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
  (F : PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted

/-- The boundaryless model gives local path connectedness on the flow manifold. -/
theorem locallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

/-- A contractible chart neighborhood contracts every loop based at its center. -/
theorem semilocallySimplyConnected : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

end DifferentialGeometry.CheegerGromovCompactness.PointedFlowData
