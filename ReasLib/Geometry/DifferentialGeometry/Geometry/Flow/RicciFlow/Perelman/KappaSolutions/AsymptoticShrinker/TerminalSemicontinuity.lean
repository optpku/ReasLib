/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker.Inputs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedGeometry.Volume.TerminalSemicontinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section TerminalReducedVolume

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.topology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.charted
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2TangentBundle
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.sigmaCompact

omit [I.Boundaryless] in
theorem terminalReducedVolume_semicontinuous_of_tendsto {p : F.M} {tau : ℝ}
    (h : Tendsto (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ))
      (𝓝 (intrinsicReducedVolume F.S 0 p tau))) :
    intrinsicReducedVolume F.S 0 p tau ≤
        liminf (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)) ∧
      limsup (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)) ≤
        intrinsicReducedVolume F.S 0 p tau :=
  ⟨h.liminf_eq.ge, h.limsup_eq.le⟩

omit [I.Boundaryless] in
theorem terminalReducedVolume_semicontinuous_of_terminal_tendsto {p : F.M}
    (h : ∀ tau ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ))
        (𝓝 (intrinsicReducedVolume F.S 0 p tau))) :
    TerminalReducedVolumeLowerSemicontinuous F p ∧
      TerminalReducedVolumeUpperSemicontinuous F p :=
  ⟨fun tau htau => (terminalReducedVolume_semicontinuous_of_tendsto F (h tau htau)).1,
    fun tau htau => (terminalReducedVolume_semicontinuous_of_tendsto F (h tau htau)).2⟩

omit [I.Boundaryless] in
theorem not_Iic_zero_subset_ancientTimeInterval_regular :
    ¬ (Set.Iic (0 : ℝ) ⊆ ancientTimeInterval.regular) :=
  fun h => ancientTimeInterval_terminal_not_regular (h (Set.mem_Iic.mpr le_rfl))

omit [I.Boundaryless] in
theorem terminalReducedVolume_semicontinuous_of_metric_eq_const {p : F.M}
    (g : SmoothRiemannianMetric I F.M) (hconst : F.S.base.metric = fun _ => g) :
    TerminalReducedVolumeLowerSemicontinuous F p ∧
      TerminalReducedVolumeUpperSemicontinuous F p := by
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  exact terminalReducedVolume_semicontinuous_of_terminal_tendsto F
    (fun tau _ => tendsto_intrinsicReducedVolume_of_metric_eq_const F.S g hconst p tau)

end TerminalReducedVolume

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
