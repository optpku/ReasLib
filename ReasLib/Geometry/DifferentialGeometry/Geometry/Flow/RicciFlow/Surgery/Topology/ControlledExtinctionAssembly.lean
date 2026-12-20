/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Orientation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparison
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Terminal.CorePresentation.Uniform
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Cutoff.Protection
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Cutoff.Precision
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricEvent
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.OrientedStage
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.CutCapReconstruction
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.ControlledExtinction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventBridge
import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.CollarFamily

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def InitialIdentification.toFiniteSurgeryHistory
    {P : OrientedThreeStage.{u}} {g : P.Metric} {H : ObservedHistory.{u}}
    (A : InitialIdentification P g H) (hn : 0 < H.eventCount)
    (bridge : (i : Fin H.eventCount) →
      DifferentialGeometry.PDE.RicciFlow.Surgery.MetricCutCapEvent
        (H.stage i.castSucc)
        (H.stage i.succ)
        (H.time i.castSucc) (H.time i.succ))
    (hbridge_initial : ∀ i : Fin H.eventCount,
      (bridge i).incoming.flow.base.metric (H.time i.castSucc) = H.initialMetric i.castSucc)
    (hbridge_output : ∀ i : Fin H.eventCount,
      (bridge i).outputMetric = H.initialMetric i.succ) :
    (H.toSurgeryFiniteSurgeryHistory hn bridge hbridge_initial hbridge_output).InitialIdentification
      P g where
  diffeomorph := A.map
  orientation_preserving :=
    preservesOrientation_of_preservesTangentOrientation
      P.orientation (H.stage 0).orientation A.map A.positive
  metric_eq := A.metric_eq

theorem exists_poincare_controlled_extinction_of_observedHistory
    (P : OrientedThreeStage.{u}) (g : P.Metric) (H : ObservedHistory.{u})
    (A : InitialIdentification P g H) [Nonempty P.Carrier]
    (hc : (i : Fin H.eventCount) → SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ i : Fin H.eventCount, ∀ c : ConnectedComponents (H.event i).discarded.Carrier,
      DifferentialGeometry.Topology.isStandardConnectedSum
        ((H.event i).discarded.component c).Carrier)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction P g) := by
  have hn : 0 < H.eventCount :=
    @ObservedHistory.eventCount_pos_of_final_empty H A.initial_nonempty hempty
  refine ⟨{ history := H.toSurgeryFiniteSurgeryHistoryOfCutCapCompletion hn hc hout
            time := H.time (Fin.last H.eventCount)
            time_pos := H.last_time_pos hn
            initial := A.toFiniteSurgeryHistory hn (H.toSurgeryEvents hc hout)
              (H.toSurgeryEvents_initial hc hout) (H.toSurgeryEvents_output hc hout)
            controlled := ?_
            extinct := ?_ }⟩
  · intro i
    exact SphericalCutCapTransition.ofSmoothCutCapTransition_poincareControlled
      (H.event i).transition (hc i) (hctrl i)
  · exact ⟨rfl, hempty⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
