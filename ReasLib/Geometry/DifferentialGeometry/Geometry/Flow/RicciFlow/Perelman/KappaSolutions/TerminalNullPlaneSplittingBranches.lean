/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.topology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.charted

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.smooth

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.sigmaCompact

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.inhabited

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.locallyPathConnected

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.semilocallySimplyConnected

theorem terminalNullPlaneSplitting_of_terminalFlat
    (hflat : ∀ x : F.M, F.rmNormSq (I := I) 0 x = 0) :
    TerminalNullPlaneSplitting (I := I) F :=
  fun _ _ _ _ _ => Or.inl hflat

theorem terminalNullPlaneSplitting_of_terminalSurfaceProduct
    (hproduct : Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0))) :
    TerminalNullPlaneSplitting (I := I) F :=
  fun _ _ _ _ _ => Or.inr hproduct

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
