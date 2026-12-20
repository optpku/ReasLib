/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.TimeDerivatives.TerminalMixedDerivatives
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomialBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomials
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Estimates.SpatialDerivatives

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance bufferedMixedTopology {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance bufferedMixedCharted {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance bufferedMixedSmooth {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance bufferedMixedC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance bufferedMixedC2 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 2 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance bufferedMixedT2 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance bufferedMixedSigma {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_normalized_klim_mixed_jet_bound
    (hdim : Module.finrank ℝ E = 3) (kappa A : ℝ) (hA : 0 ≤ A) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uH} (I := I) D),
        KLim kappa F → F.S.scalar 0 F.basepoint = 1 →
        ∀ t : ℝ, t ≤ 0 → ∀ y : F.M,
          riemannianEDistOf (I := I) (F.S.base.metric 0) F.basepoint y ≤ ENNReal.ofReal A →
          DifferentiableWithinAt ℝ (fun s => mixedCurvatureTensor F.S p q s y) (Set.Iic 0) t ∧
          mixedCurvatureNorm F.S p q t y ≤ C := by
  classical
  obtain ⟨K, _, hspatial⟩ := exists_normalized_klim_spatial_jet_constants (I := I) hdim kappa
  let B : ℕ → ℝ := fun j => shiLocalUniformBound 3 j (K A) (Real.sqrt (K A)) * K A
  refine ⟨1 + curvatureJetPolynomialNormBound (mixedJetPolynomial 3 p q) B, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  intro D F hK hbase t ht y hy
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hdiff, hbound⟩ := mixedCurvatureNorm_le_of_curvDerivNorm F.S F.isSolution hdim
    (RealTimeInterval.Iic_subset_regularWithTerminal hK.carrier_eq hK.regular_eq ht) p q y B
    (fun j _ => hspatial D F hK hbase A hA t ht j y hy)
  exact ⟨by simpa only [hK.carrier_eq] using hdiff,
    hbound.trans (le_add_of_nonneg_left zero_le_one)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
