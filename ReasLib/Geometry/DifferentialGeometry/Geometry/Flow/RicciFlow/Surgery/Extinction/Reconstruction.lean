/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.CutCapPoincareStandard
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.ControlledExtinction

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.PoincareControlledExtinction

universe u

variable {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
  {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}

theorem isStandardConnectedSum [ConnectedSpace M.Carrier]
    (W : PoincareControlledExtinction M g) :
    DifferentialGeometry.Topology.isStandardConnectedSum M.Carrier :=
  W.history.cutCapTrace.isStandardConnectedSum_of_initialIdentification_of_poincareControlled_extinct
    W.controlled_extinct_trace.1 W.controlled_extinct_trace.2 M W.initialCutCapIdentification

theorem nonempty_diffeomorph_sphere
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (W : PoincareControlledExtinction M g) [SimplyConnectedSpace M.Carrier] :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨f⟩ :=
    DifferentialGeometry.Topology.exists_diffeomorph_standardThreeSphere_of_isStandardConnectedSum
      W.isStandardConnectedSum
  exact ⟨f.trans DifferentialGeometry.Topology.standardThreeSphereLiftDiffeomorph.symm⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.PoincareControlledExtinction
