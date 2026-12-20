/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Estimates.UniversalDerivatives
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackLimit.AncientKappa
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJet
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem mixedCurvatureJet_norm_eq
    (S : SolutionOn (I := I3) (M := M) ancientTimeInterval)
    (J : MixedCurvatureJet S) (a : ℕ) (x : M)
    (hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ (fun s : ℝ => mixedCurvatureTensor S a q s x) (Iic 0) t)
    (b : ℕ) {t : ℝ} (ht : t ≤ 0) :
    J.norm a b t x = mixedCurvatureNorm S a b t x := by
  refine J.norm_eq a x (U := ancientTimeInterval.carrier) (Set.Subset.refl _) ?_ ?_ ?_ b ?_
  · exact fun _ _ => Filter.mem_of_superset self_mem_nhdsWithin Set.inter_subset_left
  · simpa only [ancientTimeInterval_carrier, Set.mem_Iic] using hdiff
  · intro s hs
    rw [ancientTimeInterval_carrier] at hs ⊢
    rw [Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hs)]
    exact (uniqueDiffOn_Iic s) s (show s ≤ s from le_rfl)
  · rwa [ancientTimeInterval_carrier]

end Bridge

section Slot

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private local instance slotThreeSpaceNeZero : NeZero (Module.finrank ℝ ThreeSpace) :=
  ⟨by simp [ThreeSpace]⟩

private local instance slotC1 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 1 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance slotC2 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 2 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem ancientKappa_mixedCurvatureTensor_differentiableWithinAt
    {kappa : ℝ} (P : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (hP : IsAncientKappaSolution (I := I3) kappa P) (hbase : PointedFlowScalarAtBase P 1)
    (p q : ℕ) {t : ℝ} (ht : t ≤ 0) :
    DifferentiableWithinAt ℝ
      (fun s : ℝ => mixedCurvatureTensor P.S p q s P.basepoint) (Iic 0) t := by
  obtain ⟨_, _, hbound⟩ := exists_normalized_klim_mixed_jet_bound (I := I3)
    finrank_euclideanSpace_fin kappa 0 le_rfl p q
  exact (hbound ancientTimeInterval P
    (ancientKappaThree_toKLim P hP finrank_euclideanSpace_fin) hbase t ht P.basepoint
    (by simp [riemannianEDistOf_self])).1

theorem ancientKappa_universal_derivatives_jet (a b : ℕ) {C : ℝ}
    (hU : UniversalMixedJetBound.{u} a b C) :
    ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval,
        IsAncientKappaSolution (I := I3) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S, J.norm a b 0 P.basepoint ≤ C := by
  intro kappa _ P hP hbase J
  have hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ
        (fun s : ℝ => mixedCurvatureTensor P.S a q s P.basepoint) (Iic 0) t :=
    fun q t ht =>
      ancientKappa_mixedCurvatureTensor_differentiableWithinAt P hP hbase a q ht
  have hbridge : J.norm a b 0 P.basepoint =
      mixedCurvatureNorm P.S a b 0 P.basepoint :=
    mixedCurvatureJet_norm_eq P.S J a P.basepoint hdiff b le_rfl
  have hjet := hU kappa P hP 0 le_rfl P.basepoint
  have hscalar : P.S.scalar 0 P.basepoint = 1 := hbase
  rw [hscalar, Real.one_rpow, mul_one] at hjet
  rw [hbridge]
  exact hjet

theorem exists_kappa_universal_derivatives_of_round (a b : ℕ) {C₁ : ℝ}
    (hround : RoundMixedJetBound.{u} a b C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval,
        IsAncientKappaSolution (I := I3) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S, J.norm a b 0 P.basepoint ≤ C := by
  obtain ⟨C, hC, hU⟩ := exists_universal_mixed_jet_bound.{u} a b hround
  exact ⟨C, hC, ancientKappa_universal_derivatives_jet a b hU⟩

end Slot

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
