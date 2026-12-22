/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker.Inputs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerNormalization
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedGeometry.Volume.TerminalSemicontinuity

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

section Ancient

variable (G : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.topology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.charted

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.smooth

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.sigmaCompact

def TerminalReducedVolumeSemicontinuityInput (p : G.M) : Prop :=
  TerminalReducedVolumeLowerSemicontinuous G p ∧
    TerminalReducedVolumeUpperSemicontinuous G p

theorem ancient_reducedVolume_antitone_of_terminalInput
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa G) (p : G.M)
    (h : TerminalReducedVolumeSemicontinuityInput (G := G) p) :
    AntitoneOn (intrinsicReducedVolume G.S 0 p) (Ioi 0) :=
  ancient_reducedVolume_antitone_of_terminal_semicontinuity G hF p h.1 h.2

omit [I.Boundaryless] in
theorem terminalReducedVolumeSemicontinuityInput_of_metric_eq_const
    (p : G.M) (g : SmoothRiemannianMetric I G.M)
    (hconst : G.S.base.metric = fun _ => g) :
    TerminalReducedVolumeSemicontinuityInput (G := G) p :=
  ⟨terminalReducedVolume_lowerSemicontinuous_of_metric_eq_const G p g hconst,
    terminalReducedVolume_upperSemicontinuous_of_metric_eq_const G p g hconst⟩

end Ancient

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
