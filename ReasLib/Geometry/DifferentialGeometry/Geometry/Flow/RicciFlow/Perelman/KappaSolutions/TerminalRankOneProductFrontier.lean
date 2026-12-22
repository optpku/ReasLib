/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Splitting.RankKernel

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

def KLimTerminalRankOneProduct (F : PointedFlowData.{u, uE, uH} (I := I) D)
    (kappa : ℝ) : Prop :=
  KLim (I := I) kappa F → Module.finrank ℝ E = 3 →
    (∀ x : F.M, terminalCurvatureRankAt (I := I) F x = 1) →
    Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0))

theorem kLimTerminalRankOneProduct_of_rankOneSplitting {kappa : ℝ}
    (hsplit : KLimTerminalRankOneSplitting (I := I) F kappa)
    (hpar : KLimTerminalParallelKernel (I := I) F kappa) :
    KLimTerminalRankOneProduct (I := I) F kappa :=
  fun hK hdim hrank => hsplit hK hdim hrank (hpar hK hdim)

theorem klim_terminal_curvature_trichotomy_of_rankOneProductFrontier {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hG2 : ∀ x : F.M, terminalCurvatureRankAt (I := I) F x ≠ 2)
    (hG3 : ∃ q : ℕ, ∀ x : F.M, terminalCurvatureRankAt (I := I) F x = q)
    (hprod : (∀ x : F.M, terminalCurvatureRankAt (I := I) F x = 1) →
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0))) :
    DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) (F.S.base.metric 0) ∨
      (∀ x : F.M, F.rmNormSq (I := I) 0 x = 0) ∨
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0)) :=
  klim_terminal_curvature_trichotomy_of_terminalRankFrontier (I := I) F hK hdim hG2 hG3
    (fun _q hq h1 => hprod (fun x => (hq x).trans h1))

theorem klim_terminal_curvature_trichotomy_of_rankOneProductNamedFrontier {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hG2 : KLimTerminalRankNeTwo (I := I) F kappa)
    (hG3 : KLimTerminalConstantRank (I := I) F kappa)
    (hprod : KLimTerminalRankOneProduct (I := I) F kappa) :
    DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) (F.S.base.metric 0) ∨
      (∀ x : F.M, F.rmNormSq (I := I) 0 x = 0) ∨
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0)) :=
  klim_terminal_curvature_trichotomy_of_rankOneProductFrontier (I := I) F hK hdim
    (fun x => hG2 hK hdim x) (hG3 hK hdim)
    (fun hx => hprod hK hdim hx)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
