/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.MetricSlot
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.ResidualDivergenceSplit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def edgeTermCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ (2 + 1) (2 + 0) :=
  -(ccOperatorFieldComp g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
    (pureTrace g₀ g₀ 2)
    (covGrad g₀ (2 + 1) (2 + 1)
      (slotInsertEndoCc g₀ 2
        (metricComparisonDifferenceEndomorphismField g₀ g₁))))

/-- Integration by parts separates the perturbed metric from its first derivative. -/
theorem deTurckPrincipalCometricTerm_pairing (q h : SmoothRiemannianMetric I M)
    (X U : SmoothCcTensor q 0 2) :
    tensorL2Inner q 0 2 X.toFun (deTurckPrincipalCometricTerm q h U).toFun =
      -tensorL2Inner q 0 3 (covGrad q 0 2 X).toFun
        (operatorFieldApply q 3 3
          (slotInsertEndoCc q 2 (metricComparisonDifferenceEndomorphismField q h))
          (covGrad q 0 2 U)).toFun -
      tensorL2Inner q 0 2 X.toFun
        (operatorFieldApply q 3 2 (-edgeTermCoeff q h) (covGrad q 0 2 U)).toFun := by
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence q 2 X
    (operatorFieldApply q 3 3
      (slotInsertEndoCc q 2 (metricComparisonDifferenceEndomorphismField q h))
      (covGrad q 0 2 U))
  rw [termResidual_covDivergence_split, ← SmoothCcTensor.inner_def X, inner_add_right,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def] at hgreen
  rw [edgeTermCoeff, neg_neg, hgreen, neg_neg, add_sub_cancel_right]

theorem edgeTerm_ibp (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 2) :
    tensorL2Inner q 0 2 U.toFun (deTurckPrincipalCometricTerm q h U).toFun -
      metricSlotPairing q h 2 0 U =
    tensorL2Inner q 0 2 U.toFun
      (operatorFieldApply q 3 2 (edgeTermCoeff q h) (iteratedCovGrad q 0 2 1 U)).toFun := by
  rw [deTurckPrincipalCometricTerm_pairing, operatorFieldApplication_neg_left,
    ← SmoothCcTensor.inner_def U, inner_neg_right, SmoothCcTensor.inner_def,
    metricSlotPairing, metricSlotForm, iteratedCovGrad_zero,
    operatorFieldComposition_zero_eq_operatorFieldApply, slotExtendIter]
  rw [sub_neg_eq_add, sub_neg_eq_add, add_right_comm, neg_add_cancel, zero_add]
  rfl

theorem two_mul_inner_ccTensorToHs_deTurckPrincipalCometricTerm_le
    (g₀ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∀ (g₁ : SmoothRiemannianMetric I M)
      (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ),
      (∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g₀.inner y v w + h y v w) →
      ∀ {δ : ℝ}, δ < 1 → 0 ≤ δ → metricCauchySchwarzBound g₀ h δ →
      ∃ Clower : ℝ, 0 ≤ Clower ∧
        ∀ (u₀ : SmoothCcTensor g₀ 0 2),
          2 * (inner ℝ (ccTensorToHs g₀ 2 ((n : ℕ) : ℝ) u₀)
                (ccTensorToHs g₀ 2 ((n : ℕ) : ℝ)
                  (deTurckPrincipalCometricTerm g₀ g₁ u₀)) : ℝ) ≤
            2 * (δ / (1 - δ) + 1 / 4) *
                ‖ccTensorToHs g₀ 2 (((n : ℕ) : ℝ) + 1) u₀‖ ^ 2 +
              Clower * ‖ccTensorToHs g₀ 2 ((n : ℕ) : ℝ) u₀‖ ^ 2 := by
  intro g₁ h htie δ hδ_lt hδ_nn hδ
  obtain ⟨C, hC, hcomm⟩ := metricSlot_energy_le g₀ g₁ 2 n
    (deTurckPrincipalCometricTerm g₀ g₁) (-edgeTermCoeff g₀ g₁)
    (deTurckPrincipalCometricTerm_pairing g₀ g₁) h htie hδ_lt hδ_nn hδ
  have hκ : 0 ≤ δ / (1 - δ) := div_nonneg hδ_nn (sub_nonneg.mpr hδ_lt.le)
  obtain ⟨D, hD, habsorb⟩ := cc_dirichlet_jet_energy_le g₀ 2 n hκ hC
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨2 * D, by positivity, fun U => ?_⟩
  have hpair := ccTensorToHs_inner_split g₀ 0 n U (deTurckPrincipalCometricTerm g₀ g₁ U)
  rw [zero_add, oneMinusConnLapSmoothIter_zero] at hpair
  rw [hpair, mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((hcomm U).trans (habsorb U)) (by norm_num)

theorem two_mul_inner_ccTensorToHs_deTurckPrincipalCometricTerm_lt_one
    (g₀ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∀ (g₁ : SmoothRiemannianMetric I M)
      (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ),
      (∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g₀.inner y v w + h y v w) →
      ∀ {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ → metricCauchySchwarzBound g₀ h δ →
      ∃ Cupper Clower : ℝ, Cupper < 1 ∧ 0 ≤ Cupper ∧ 0 ≤ Clower ∧
        ∀ (u₀ : SmoothCcTensor g₀ 0 2),
          2 * (inner ℝ (ccTensorToHs g₀ 2 ((n : ℕ) : ℝ) u₀)
                (ccTensorToHs g₀ 2 ((n : ℕ) : ℝ)
                  (deTurckPrincipalCometricTerm g₀ g₁ u₀)) : ℝ) ≤
            2 * Cupper *
                ‖ccTensorToHs g₀ 2 (((n : ℕ) : ℝ) + 1) u₀‖ ^ 2 +
              Clower * ‖ccTensorToHs g₀ 2 ((n : ℕ) : ℝ) u₀‖ ^ 2 := by
  intro g₁ h htie δ hδ_le hδ_nn hδ
  have hδ_lt : δ < 1 := by linarith
  obtain ⟨Clower, hClower_nn, hbound⟩ :=
    two_mul_inner_ccTensorToHs_deTurckPrincipalCometricTerm_le
      g₀ n g₁ h htie hδ_lt hδ_nn hδ
  have hone_sub : (0 : ℝ) < 1 - δ := by linarith
  have hκ_le : δ / (1 - δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hone_sub]
    linarith
  refine ⟨δ / (1 - δ) + 1 / 4, Clower, by linarith, by positivity, hClower_nn, hbound⟩

end Spectral
end Analysis
end DifferentialGeometry

end
