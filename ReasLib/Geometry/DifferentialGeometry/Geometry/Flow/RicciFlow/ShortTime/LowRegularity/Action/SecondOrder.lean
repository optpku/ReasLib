/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScale
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound

/-! # The second-order DeTurck action on two consecutive Sobolev scales

Both realizations use the same coefficient-linear differential operator.
Compatibility does not require a bound on the coefficient. On a three-dimensional
manifold the second jet alone controls the two operator norms.
-/

noncomputable section

open Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g) :
    TensorHs g 0 2 (4 : ℝ) →L[ℝ]
      TensorHs g 0 2 (2 : ℝ) :=
  covariantDifferentialOperatorHs g 2 2 2 2 (by norm_num) A.secondOrderCoefficient

noncomputable def LowerScaleActionCoefficients.secondOrderActionThirdToFirstOrder
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g) :
    TensorHs g 0 2 (3 : ℝ) →L[ℝ]
      TensorHs g 0 2 (1 : ℝ) :=
  (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))).comp
    (covariantDifferentialOperatorHs g 2 2 2 1 (by norm_num) A.secondOrderCoefficient)

theorem secondOrderActionFourthToSecondOrder_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.secondOrderActionFourthToSecondOrder
        (ccTensorToHs g 2 (4 : ℝ) W) =
      ccTensorToHs g 2 (2 : ℝ)
        (A.secondOrderAction W) := by
  exact covariantDifferentialOperatorHs_apply_ccTensorToHs g 2 2 2 2
    (σ := 4) (by norm_num) A.secondOrderCoefficient W

theorem secondOrderActionThirdToFirstOrder_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.secondOrderActionThirdToFirstOrder
        (ccTensorToHs g 2 (3 : ℝ) W) =
      ccTensorToHs g 2 (1 : ℝ)
        (A.secondOrderAction W) := by
  rw [LowerScaleActionCoefficients.secondOrderActionThirdToFirstOrder,
    ContinuousLinearMap.comp_apply, covariantDifferentialOperatorHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]
  rfl

theorem secondOrderAction_sobolev_extensions_commute
    (g : SmoothRiemannianMetric I M) (A : LowerScaleActionCoefficients g) :
    (tensorHsInclusion (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (A.secondOrderActionFourthToSecondOrder) =
      (A.secondOrderActionThirdToFirstOrder).comp
        (tensorHsInclusion (g := g)
          (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)) := by
  apply ContinuousLinearMap.ext
  intro U
  have h := tensorHsInclusion_covariantDifferentialOperatorHs g 2 2 2
    (k := 2) (l := 1) (σ := 4) (τ := 3)
    (by norm_num) (by norm_num) (by decide) (by norm_num) A.secondOrderCoefficient U
  exact (tensorHsInclusion_trans_apply (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (by norm_num : ((1 : ℕ) : ℝ) ≤ 2) _).trans
      (congrArg (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))) h)

theorem secondOrderAction_sobolev_extension_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : LowerScaleActionCoefficients g) (B : ℝ), 0 ≤ B →
        covariantJetNormSq g 2 A.secondOrderCoefficient ≤ B ^ 2 →
        ‖A.secondOrderActionFourthToSecondOrder‖ ≤ C * B ∧
        ‖A.secondOrderActionThirdToFirstOrder‖ ≤ C * B := by
  obtain ⟨Ch, hCh, hh⟩ :=
    covariantDifferentialOperatorHs_norm_of_secondOrderJet hDim g 2 2 2 2
      (σ := 4) (by decide) (by norm_num)
  obtain ⟨Cl, hCl, hl⟩ :=
    covariantDifferentialOperatorHs_norm_of_secondOrderJet hDim g 2 2 2 1
      (σ := 3) (by decide) (by norm_num)
  refine ⟨max Ch Cl, hCh.trans (le_max_left _ _), fun A B hB hjet => ⟨?_, ?_⟩⟩
  · exact (hh A.secondOrderCoefficient B hB hjet).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · let ι := tensorHsInclusion (g := g) (r := 0) (s := 2)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let D := covariantDifferentialOperatorHs g 2 2 2 1 (σ := 3)
      (by norm_num) A.secondOrderCoefficient
    refine (ι.opNorm_comp_le D).trans ?_
    have hι : ‖ι‖ ≤ 1 := tensorHsInclusion_opNorm_le_one _
    exact (mul_le_of_le_one_left (norm_nonneg _) hι).trans
      ((hl A.secondOrderCoefficient B hB hjet).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))

theorem secondOrderAction_sobolev_extension_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A B : LowerScaleActionCoefficients g) (R : ℝ), 0 ≤ R →
        covariantJetNormSq g 2 (A.secondOrderCoefficient - B.secondOrderCoefficient) ≤ R ^ 2 →
        ‖A.secondOrderActionFourthToSecondOrder -
            B.secondOrderActionFourthToSecondOrder‖ ≤ C * R ∧
        ‖A.secondOrderActionThirdToFirstOrder -
            B.secondOrderActionThirdToFirstOrder‖ ≤ C * R := by
  obtain ⟨C, hC, hpair⟩ := secondOrderAction_sobolev_extension_bounds hDim g
  refine ⟨C, hC, fun A B R hR hjet => ?_⟩
  let D := { A with secondOrderCoefficient := A.secondOrderCoefficient - B.secondOrderCoefficient }
  have h := hpair D R hR hjet
  simpa only [D, LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder,
    LowerScaleActionCoefficients.secondOrderActionThirdToFirstOrder, map_sub,
    ContinuousLinearMap.comp_sub] using h

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
