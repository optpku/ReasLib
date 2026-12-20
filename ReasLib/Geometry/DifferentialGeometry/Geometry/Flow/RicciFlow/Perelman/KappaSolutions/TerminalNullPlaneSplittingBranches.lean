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

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitTopology
attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitCharted

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitSmooth

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitC1

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitT2

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.harnackLimitSigmaCompact

attribute [local instance] DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.terminalTrichotomyInhabited

local instance terminalBranchesLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance terminalBranchesSemilocallySimplyConnected : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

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
