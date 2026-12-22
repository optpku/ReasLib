/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.MovingPairTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Analysis.Normed.ContinuousMultilinearMap
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.FirstOrder.Fiber
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Palatini

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (gFibreOpBound ccTensorBilinSymm ccTensorBilin ccTensorBilin_apply ccTensorModel
    ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open CurvatureCoefficientDifferenceJetTower

namespace CurvatureCoefficientDifferenceJetTower

omit [SigmaCompactSpace M] in
lemma cometricDoublePairTraceCoefficient_self_covGrad_eq_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 6 2 (cometricDoublePairTraceCoefficient g₀ g₀) = 0 := by
  rw [cometricDoublePairTraceCoefficient]
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ 6 4 2
    (pureTrace g₀ g₀ 2) (pureTrace g₀ g₀ 4)]
  rw [pureTrace_self_covGrad_eq_zero g₀ 2]
  rw [pureTrace_self_covGrad_eq_zero g₀ 4]
  rw [operatorFieldComposition_zero_left g₀ 6 4 3
    (pureTrace g₀ g₀ 4)]
  rw [operatorFieldComposition_zero_right g₀ 6 5 3
    (slotExtend (I := I) (M := M) g₀ 4 2 (pureTrace g₀ g₀ 2))]
  rw [add_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma tensor0S_zero_rank_decomp (x : M) (t : Tensor0SSpace 0 I x) :
    t = (Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0)) • unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [show m = (fun i : Fin 0 => i.elim0 : Fin 0 → E) from by
    funext k
    exact k.elim0]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x)
      (fun i : Fin 0 => i.elim0) = 1 from by
    rw [unitTensor, Tensor0SSpace.toModel_ofModel]
    rfl]
  rw [smul_eq_mul, mul_one]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem mixedCoeff_backgroundDifference_eq_pairTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) D) v =
      2 * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x
            ![v 0, v 1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x)] *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x)] := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) D) =
        (riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x D -
          riemannBiContrFib (I := I) g₀ x D) from by
      rw [show ((ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) =
        (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁).toSection x -
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rfl]
    rw [Tensor0SSpace.toModel_sub, sub_apply]
    rw [show riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x =
        riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁
          (smoothOrthoFrame (I := I) g₀ x) x from rfl]
    rw [show riemannBiContrFib (I := I) g₀ x =
        riemannBiContrFibFixedFrame (I := I) g₀ (smoothOrthoFrame (I := I) g₀ x) x from rfl]
    rw [riemannMixedBiContrFibFixedFrame_toModel (I := I) g₀ g₁
      (smoothOrthoFrame (I := I) g₀ x) x D v]
    rw [riemannBiContrFibFixedFrame_toModel (I := I) g₀ (smoothOrthoFrame (I := I) g₀ x) x D v]
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [riemannLoweredBackgroundDifference_unitModel_apply (I := I) (M := M) g₀ g₁ x
      (![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x)] :
          Fin 4 → E)]
    simp
    ring
  rw [hLHS]
  set X : SmoothCcTensor g₀ 0 4 :=
    riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ with hX_def
  have hRHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) v =
      2 * ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x)] *
          unitModel (I := I) (M := M) g₀ 4 X x
            ![v 0, v 1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x)] := by
    rw [show (((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) =
        (2 : ℝ) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rw [show ((2 : ℝ) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) :
        TensorRSSpace 2 2 I x) D =
        (2 : ℝ) • (((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) from rfl]
    rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
    congr 1
    exact cometricDoublePairTraceCoefficient_apply g₀ g₀ X x D v
  rw [hRHS]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end CurvatureCoefficientDifferenceJetTower

theorem riemannianFiberNormSq_iteratedCovGrad_riemannMixedCoeff_backgroundDifference_le_loweredDifference
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
          C i * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) := by
  classical
  have hcB : ∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ (6 + j) (2 + j) x
        ((slotExtendIter (I := I) (M := M) g₀ 6 2 j
          (cometricDoublePairTraceCoefficient g₀ g₀)).toSection x) ≤ c := fun j =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ (6 + j) (2 + j)
      (slotExtendIter (I := I) (M := M) g₀ 6 2 j (cometricDoublePairTraceCoefficient g₀ g₀))
  choose cB hcB0 hcBb using hcB
  refine ⟨fun i => 4 * cB i * ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ)),
    fun i => by
      have := hcB0 i
      positivity, ?_⟩
  intro g₁ i x
  rw [mixedCoeff_backgroundDifference_eq_pairTrace (I := I) (M := M) g₀ g₁]
  set WB : SmoothCcTensor g₀ 2 6 :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) with hWB_def
  have hsmul : (iteratedCovGrad (I := I) g₀ 2 2 i
      ((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        WB)).toSection x =
      (2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          WB)).toSection x) := by
    rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [SmoothCcTensor.toSection_smul]
    rfl
  rw [hsmul, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  rw [iteratedCovGrad_operatorFieldComposition_parallel_left (I := I) (M := M) g₀ 2 6 2
    (cometricDoublePairTraceCoefficient g₀ g₀) (cometricDoublePairTraceCoefficient_self_covGrad_eq_zero g₀) WB i]
  have hcomp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
        (slotExtendIter (I := I) (M := M) g₀ 6 2 i (cometricDoublePairTraceCoefficient g₀ g₀))
        (iteratedCovGrad (I := I) g₀ 2 6 i WB)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ (6 + i) (2 + i) x
          ((slotExtendIter (I := I) (M := M) g₀ 6 2 i
            (cometricDoublePairTraceCoefficient g₀ g₀)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x) := by
    rw [operatorFieldComposition_toSection]
    exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 2 (6 + i) (2 + i) x
      ((slotExtendIter (I := I) (M := M) g₀ 6 2 i
        (cometricDoublePairTraceCoefficient g₀ g₀)).toSection x)
      ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x)
  have hWBjets : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ)) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 4 i
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) := by
    have heq1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 6 i
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) := by
      rw [hWB_def]
      exact riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 2 6 pairTracePermutation
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
    rw [heq1]
    have hstep1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 6 i
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 5 i
              (slotExtend (I := I) (M := M) g₀ 0 4
                (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
        (slotExtend (I := I) (M := M) g₀ 0 4
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) i x
    have hstep2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 5 i
          (slotExtend (I := I) (M := M) g₀ 0 4
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) i x
    have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 6 i
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x)
        ≤ (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 5 i
              (slotExtend (I := I) (M := M) g₀ 0 4
                (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) :=
          hstep1
      _ ≤ (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)) :=
          mul_le_mul_of_nonneg_left hstep2 hfr
      _ = ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ)) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) := by
          ring
  have hriemannianFiberNormSq_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + i) x
    ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x)
  have hCD_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + i) x
    ((iteratedCovGrad (I := I) g₀ 0 4 i
      (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)
  calc (2 : ℝ) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (slotExtendIter (I := I) (M := M) g₀ 6 2 i (cometricDoublePairTraceCoefficient g₀ g₀))
          (iteratedCovGrad (I := I) g₀ 2 6 i WB)).toSection x)
      ≤ (2 : ℝ) ^ 2 * (riemannianFiberNormSq (I := I) (M := M) g₀ (6 + i) (2 + i) x
          ((slotExtendIter (I := I) (M := M) g₀ 6 2 i
            (cometricDoublePairTraceCoefficient g₀ g₀)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x)) := by
        exact mul_le_mul_of_nonneg_left hcomp (sq_nonneg 2)
    _ ≤ (2 : ℝ) ^ 2 * (cB i *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 6 i WB).toSection x)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hcBb i x) hriemannianFiberNormSq_nn) (sq_nonneg 2)
    _ ≤ (2 : ℝ) ^ 2 * (cB i * (((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ)) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWBjets (hcB0 i)) (by norm_num)
    _ = (4 * cB i * ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ))) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) := by
        ring

theorem riemannianFiberNormSq_iteratedCovGrad_riemannG1LoweringDifference_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CAd, hCAd_nn, hCAd⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_bound g₀ 0 4
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)
  set BB : ℕ → ℕ → ℝ := fun i i' => ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
    ∑ l ∈ Finset.range (i + 1 - i'),
      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) + 2 * cbg l) with hBB_def
  have hBBsum_nn : ∀ i i', 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) + 2 * cbg l) := by
    intro i i'
    refine Finset.sum_nonneg fun l _ => add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (by norm_num) (hCAd_nn l))
        (Combinatorics.antidiagonalTuplePairCount_nonneg (i' + 1) (l + 3))
    · exact mul_nonneg (by norm_num) (hcbg_nn l)
  have hc0fac_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have hBB_nn : ∀ i i', 0 ≤ BB i i' := by
    intro i i'
    rw [hBB_def]
    exact mul_nonneg hc0fac_nn (hBBsum_nn i i')
  have hBBval : ∀ i i', BB i i' = ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
      ∑ l ∈ Finset.range (i + 1 - i'),
        (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) + 2 * cbg l) := by
    intro i i'
    rw [hBB_def]
  clear_value BB
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) ^ 3 * BB i i',
    fun i => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ =>
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hBB_nn i i')), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hgoal_eq : (∑ k ∈ Finset.range (i + 3),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n, b (e m)) =
      ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k := rfl
  rw [hgoal_eq]
  set WW : ℝ := ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k
    with hWW_def
  have hgsum_le_WW : ∀ m : ℕ, m ≤ i + 3 →
      (∑ k ∈ Finset.range m, Combinatorics.antidiagonalTupleGrid b k) ≤ WW := by
    intro m hm
    rw [hWW_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm) ?_
    intro k _ _
    exact Combinatorics.antidiagonalTupleGrid_nonneg b hb k
  have hWW_nn : 0 ≤ WW := by
    rw [hWW_def]
    exact Finset.sum_nonneg fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k
  have hWW_ge1 : (1 : ℝ) ≤ WW := by
    rw [hWW_def]
    calc (1 : ℝ) = Combinatorics.antidiagonalTupleGrid b 0 :=
          (Combinatorics.antidiagonalTupleGrid_zero b).symm
      _ ≤ ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k :=
          Finset.single_le_sum
            (f := fun k => Combinatorics.antidiagonalTupleGrid b k)
            (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
            (Finset.mem_range.mpr (by omega))
  clear_value WW
  rw [riemannG1LoweringDifference_slotInsert_repr (I := I) (M := M) g₀ g₁ T htie]
  rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 4) 1)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
      (slotInsertEndoCc (I := I) (M := M) g₀ 3
        (perturbationSharpEndoField (I := I) (M := M) g₀ T))
      (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))) i x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    (I := I) (M := M) g₀ i 0 4 4
    (slotInsertEndoCc (I := I) (M := M) g₀ 3
      (perturbationSharpEndoField (I := I) (M := M) g₀ T))
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)) x) ?_
  have hL01 : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x) ≤
      2 * CAd l * (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) +
        2 * cbg l := by
    intro l
    rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 1) (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) l x]
    have hsplit : riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁ =
        riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ +
          riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀ := by
      rw [riemannLoweredBackgroundDifference, sub_add_cancel]
    have hsec : (iteratedCovGrad (I := I) g₀ 0 4 l
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x := by
      rw [hsplit, iteratedCovGrad_add, SmoothCcTensor.toSection_add]
      rfl
    rw [hsec]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + l) x _ _) ?_
    have h1 := hCAd g₁ T htie hδ_le hδ0 hbound l x
    rw [show (∑ k ∈ Finset.range (l + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n, b (e m)) =
        ∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k from rfl] at h1
    have h2 := hcbg l x
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    exact add_le_add (by simpa only [mul_assoc] using h1') h2'
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
          ((iteratedCovGrad (I := I) g₀ 4 4 i'
            (slotInsertEndoCc (I := I) (M := M) g₀ 3
              (perturbationSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) ^ 3 * BB i i') * WW := by
    intro i' hi'
    have hi'le : i' ≤ i := by
      rw [Finset.mem_range] at hi'; omega
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (2 * CAd l * (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) +
            2 * cbg l) :=
      Finset.sum_le_sum fun l _ => hL01 l
    have hprod_nn1 : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _
    have hsum2_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        (2 * CAd l * (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) +
          2 * cbg l) := by
      refine Finset.sum_nonneg fun l _ => add_nonneg ?_ ?_
      · exact mul_nonneg (mul_nonneg (by norm_num) (hCAd_nn l))
          (Finset.sum_nonneg fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
      · exact mul_nonneg (by norm_num) (hcbg_nn l)
    have hpairsum : ∀ gsA : ℝ, 0 ≤ gsA →
        (∀ m3ok : ∀ l ∈ Finset.range (i + 1 - i'),
          gsA * (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) ≤
            Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) * WW, gsA ≤ WW →
        gsA * ∑ l ∈ Finset.range (i + 1 - i'),
          (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l) ≤
        (∑ l ∈ Finset.range (i + 1 - i'),
          (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) + 2 * cbg l)) * WW) := by
      intro gsA hgsA_nn hm3 hgsA_le
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have h1 : gsA * (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
          Combinatorics.antidiagonalTupleGrid b k)) ≤
          2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) * WW := by
        calc gsA * (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid b k))
            = (2 * CAd l) * (gsA * (∑ k ∈ Finset.range (l + 3),
              Combinatorics.antidiagonalTupleGrid b k)) := by ac_rfl
          _ ≤ (2 * CAd l) * (Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) * WW) := by
              refine mul_le_mul_of_nonneg_left (hm3 l hl) ?_
              exact mul_nonneg (by norm_num) (hCAd_nn l)
          _ = 2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) * WW := by ac_rfl
      have h2 : gsA * (2 * cbg l) ≤ 2 * cbg l * WW := by
        calc gsA * (2 * cbg l) = (2 * cbg l) * gsA := by ac_rfl
          _ ≤ (2 * cbg l) * WW := by
              refine mul_le_mul_of_nonneg_left hgsA_le ?_
              exact mul_nonneg (by norm_num) (hcbg_nn l)
          _ = 2 * cbg l * WW := rfl
      calc gsA * (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l)
          = gsA * (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
              Combinatorics.antidiagonalTupleGrid b k)) + gsA * (2 * cbg l) :=
            mul_add _ _ _
        _ ≤ 2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) * WW + 2 * cbg l * WW :=
            add_le_add h1 h2
        _ = (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (i' + 1) (l + 3) + 2 * cbg l) * WW :=
          (add_mul _ _ _).symm
    have hSIsymm : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
        ((iteratedCovGrad (I := I) g₀ 4 4 i'
          (slotInsertEndoCc (I := I) (M := M) g₀ 3
            (perturbationSharpEndoField (I := I) (M := M) g₀ T))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 3 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i') x
            ((iteratedCovGrad (I := I) g₀ 0 2 i'
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotInsert3_perturbationSharp_le (I := I) (M := M) g₀ T i' x
    cases i' with
    | zero =>
        have hsym0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 := by
          rw [iteratedCovGrad_zero]
          refine le_trans (riemannianFiberNormSq_tensorSymmetrization_le_finrank_sq_mul_sq g₀ T hbound x) ?_
          have hδsq : δ ^ 2 ≤ δ₀ ^ 2 :=
            (sq_le_sq₀ hδ0 (le_trans hδ0 hδ_le)).2 hδ_le
          exact mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)
        have hm3 : ∀ l ∈ Finset.range (i + 1 - 0),
            ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) *
              (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) ≤
            ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) *
              (Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) * WW) := by
          intro l hl
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hl_le : l ≤ i := by
            rw [Finset.mem_range] at hl; omega
          have hgs := Combinatorics.antidiagonalTupleGridWindow_mul_le_of_add_le b hb (0 + 1) (l + 3) (i + 3) (by omega)
          have h1eq : (∑ k ∈ Finset.range (0 + 1),
              Combinatorics.antidiagonalTupleGrid b k) = 1 := by
            rw [Finset.sum_range_one, Combinatorics.antidiagonalTupleGrid_zero]
          unfold Combinatorics.antidiagonalTupleGridWindow at hgs
          rw [h1eq, one_mul] at hgs
          refine le_trans hgs ?_
          refine mul_le_mul_of_nonneg_left ?_ (Combinatorics.antidiagonalTuplePairCount_nonneg _ _)
          exact hgsum_le_WW (i + 3) (le_refl _)
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + 0) x
              ((iteratedCovGrad (I := I) g₀ 4 4 0
                (slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (perturbationSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - 0),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 4 l
                  (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x)
            ≤ ((Module.finrank ℝ E : ℝ) ^ 3 *
                ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2)) *
              ∑ l ∈ Finset.range (i + 1 - 0),
                (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
                  Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l) := by
              refine mul_le_mul (le_trans hSIsymm ?_) hA2 hprod_nn1
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
                  (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
              exact mul_le_mul_of_nonneg_left hsym0
                (pow_nonneg (Nat.cast_nonneg _) 3)
          _ = (Module.finrank ℝ E : ℝ) ^ 3 *
              (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) *
                ∑ l ∈ Finset.range (i + 1 - 0),
                  (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
                    Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l)) := by ac_rfl
          _ ≤ (Module.finrank ℝ E : ℝ) ^ 3 *
              ((∑ l ∈ Finset.range (i + 1 - 0),
                (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l)) *
                (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) * WW)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_le_sum fun l hl => ?_
              have hc0nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 :=
                mul_nonneg (sq_nonneg _) (sq_nonneg _)
              have hCADl := hCAd_nn l
              have hcbgl := hcbg_nn l
              have hml := hm3 l hl
              have hgsl_nn : 0 ≤ ∑ k ∈ Finset.range (l + 3),
                  Combinatorics.antidiagonalTupleGrid b k :=
                Finset.sum_nonneg fun k _ =>
                  Combinatorics.antidiagonalTupleGrid_nonneg b hb k
              have hgspc_nn := Combinatorics.antidiagonalTuplePairCount_nonneg (0 + 1) (l + 3)
              nlinarith only [mul_le_mul_of_nonneg_left hml (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCADl),
                mul_nonneg hc0nn hcbgl, hWW_ge1, hWW_nn,
                mul_nonneg (mul_nonneg hc0nn hcbgl) (sub_nonneg.mpr hWW_ge1)]
          _ ≤ ((Module.finrank ℝ E : ℝ) ^ 3 * BB i 0) * WW := by
              rw [hBBval i 0]
              have hsum_nn := hBBsum_nn i 0
              have hc0nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 := by positivity
              have hfr3 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 3 := by positivity
              have hstep : ((∑ l ∈ Finset.range (i + 1 - 0),
                  (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l)) *
                    (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) * WW)) ≤
                  (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
                    ∑ l ∈ Finset.range (i + 1 - 0),
                      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l)) * WW := by
                have hsum_nn0 := hBBsum_nn i 0
                nlinarith only [mul_nonneg hsum_nn0 hWW_nn]
              calc (Module.finrank ℝ E : ℝ) ^ 3 *
                    ((∑ l ∈ Finset.range (i + 1 - 0),
                      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l)) *
                      (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2) * WW))
                  ≤ (Module.finrank ℝ E : ℝ) ^ 3 *
                      ((((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
                        ∑ l ∈ Finset.range (i + 1 - 0),
                          (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l)) * WW) :=
                    mul_le_mul_of_nonneg_left hstep hfr3
                _ = ((Module.finrank ℝ E : ℝ) ^ 3 *
                      (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
                        ∑ l ∈ Finset.range (i + 1 - 0),
                          (2 * CAd l * Combinatorics.antidiagonalTuplePairCount (0 + 1) (l + 3) + 2 * cbg l))) * WW := by
                    ac_rfl
    | succ i'' =>
        have hb_le_grid : b (i'' + 1) ≤ Combinatorics.antidiagonalTupleGrid b (i'' + 1) := by
          have hmem : (fun _ : Fin 1 => (i'' + 1)) ∈
              Finset.Nat.antidiagonalTuple 1 (i'' + 1) := by
            rw [Finset.Nat.mem_antidiagonalTuple]
            rw [Fin.sum_univ_one]
          have := DifferentialGeometry.Combinatorics.prodTerm_le_antidiagonalTupleGrid b hb (i'' + 1) 1
            (show (1 : ℕ) < (i'' + 1) + 1 by omega) (fun _ => (i'' + 1)) hmem
          simpa using this
        have hgrid_le_gsum : Combinatorics.antidiagonalTupleGrid b (i'' + 1) ≤
            ∑ k ∈ Finset.range ((i'' + 1) + 1), Combinatorics.antidiagonalTupleGrid b k :=
          Finset.single_le_sum
            (f := fun k => Combinatorics.antidiagonalTupleGrid b k)
            (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
            (Finset.mem_range.mpr (by omega))
        have hsym_le : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i'' + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i'' + 1)
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
            ∑ k ∈ Finset.range ((i'' + 1) + 1), Combinatorics.antidiagonalTupleGrid b k :=
          le_trans (riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le (I := I) (M := M) g₀ T (i'' + 1) x)
            (le_trans hb_le_grid hgrid_le_gsum)
        have hm3 : ∀ l ∈ Finset.range (i + 1 - (i'' + 1)),
            (∑ k ∈ Finset.range ((i'' + 1) + 1), Combinatorics.antidiagonalTupleGrid b k) *
              (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) ≤
            Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) * WW := by
          intro l hl
          have hl_le : l ≤ i - (i'' + 1) := by
            rw [Finset.mem_range] at hl
            omega
          have hii : i'' + 1 ≤ i := hi'le
          have hgs := Combinatorics.antidiagonalTupleGridWindow_mul_le_of_add_le b hb ((i'' + 1) + 1) (l + 3) (i + 3) (by omega)
          refine le_trans hgs ?_
          refine mul_le_mul_of_nonneg_left ?_ (Combinatorics.antidiagonalTuplePairCount_nonneg _ _)
          exact hgsum_le_WW (i + 3) (le_refl _)
        have hgsA_le : (∑ k ∈ Finset.range ((i'' + 1) + 1),
            Combinatorics.antidiagonalTupleGrid b k) ≤ WW :=
          hgsum_le_WW ((i'' + 1) + 1) (by omega)
        have hgsA_nn : 0 ≤ ∑ k ∈ Finset.range ((i'' + 1) + 1),
            Combinatorics.antidiagonalTupleGrid b k :=
          Finset.sum_nonneg fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k
        have hmain := hpairsum (∑ k ∈ Finset.range ((i'' + 1) + 1),
          Combinatorics.antidiagonalTupleGrid b k) hgsA_nn
          (fun l hl => by
            calc (∑ k ∈ Finset.range ((i'' + 1) + 1),
                  Combinatorics.antidiagonalTupleGrid b k) *
                  (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k)
                ≤ Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) * WW := hm3 l hl)
          hgsA_le
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + (i'' + 1)) x
              ((iteratedCovGrad (I := I) g₀ 4 4 (i'' + 1)
                (slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (perturbationSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 4 l
                  (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x)
            ≤ ((Module.finrank ℝ E : ℝ) ^ 3 *
                ∑ k ∈ Finset.range ((i'' + 1) + 1), Combinatorics.antidiagonalTupleGrid b k) *
              ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
                  Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l) := by
              refine mul_le_mul (le_trans hSIsymm ?_) hA2 hprod_nn1
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hgsA_nn)
              exact mul_le_mul_of_nonneg_left hsym_le
                (pow_nonneg (Nat.cast_nonneg _) 3)
          _ = (Module.finrank ℝ E : ℝ) ^ 3 *
              ((∑ k ∈ Finset.range ((i'' + 1) + 1), Combinatorics.antidiagonalTupleGrid b k) *
                ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                  (2 * CAd l * (∑ k ∈ Finset.range (l + 3),
                    Combinatorics.antidiagonalTupleGrid b k) + 2 * cbg l)) := by ac_rfl
          _ ≤ (Module.finrank ℝ E : ℝ) ^ 3 *
              ((∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l)) * WW) := by
              have hfr3' : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 3 :=
                pow_nonneg (Nat.cast_nonneg _) _
              exact mul_le_mul_of_nonneg_left hmain hfr3'
          _ ≤ ((Module.finrank ℝ E : ℝ) ^ 3 * BB i (i'' + 1)) * WW := by
              rw [hBBval i (i'' + 1)]
              have hsum_nn := hBBsum_nn i (i'' + 1)
              have hc0nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 :=
                mul_nonneg (sq_nonneg _) (sq_nonneg _)
              have hfr3 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 3 :=
                pow_nonneg (Nat.cast_nonneg _) _
              have hstep : (∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                  (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l)) ≤
                  ((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
                    ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l) := by
                have hfac : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1 :=
                  le_add_of_nonneg_left hc0nn
                simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hsum_nn
              calc (Module.finrank ℝ E : ℝ) ^ 3 *
                    ((∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                      (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l)) * WW)
                  = ((Module.finrank ℝ E : ℝ) ^ 3 *
                      ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                        (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l)) *
                      WW := by ac_rfl
                _ ≤ ((Module.finrank ℝ E : ℝ) ^ 3 *
                      (((Module.finrank ℝ E : ℝ) ^ 2 * δ₀ ^ 2 + 1) *
                        ∑ l ∈ Finset.range (i + 1 - (i'' + 1)),
                          (2 * CAd l * Combinatorics.antidiagonalTuplePairCount ((i'' + 1) + 1) (l + 3) + 2 * cbg l))) *
                      WW := by
                    refine mul_le_mul_of_nonneg_right ?_ hWW_nn
                    exact mul_le_mul_of_nonneg_left hstep hfr3
  calc diagonalGridGrowthFactor (E := E) i *
        ∑ i' ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
              ((iteratedCovGrad (I := I) g₀ 4 4 i'
                (slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (perturbationSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 4 l
                  (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ∑ i' ∈ Finset.range (i + 1), ((Module.finrank ℝ E : ℝ) ^ 3 * BB i i') * WW :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (diagonalGridGrowthFactor_nonneg (E := E) i)
    _ = (diagonalGridGrowthFactor (E := E) i *
          ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) ^ 3 * BB i i') * WW := by
        rw [← Finset.sum_mul]
        ac_rfl

namespace CurvatureCoefficientDifferenceJetTower

attribute [instance] DifferentialGeometry.Analysis.Spectral.pointwiseTensorRSModelNormedSpace

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem riemannCoeff_eq_pairTrace_L11 (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      ((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁)))).toSection x) D) =
      (2 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁)))).toSection x) D) := by
    rw [show (((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁)))).toSection x) =
        (2 : ℝ) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hsmul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [cometricDoublePairTraceCoefficient_apply g₀ g₁
    (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁).toSection x) D) =
      riemannBiContrFib (I := I) g₁ x D from rfl]
  rw [show riemannBiContrFib (I := I) g₁ x =
      riemannBiContrFibFixedFrame (I := I) g₁ (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [riemannBiContrFibFixedFrame_toModel (I := I) g₁ (smoothOrthoFrame (I := I) g₁ x) x D v]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₁ g₁ x
    (![v 0, v 1,
      tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x)] :
        Fin 4 → E)]
  simp
  ring

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem riemannMixedCoeff_eq_pairTrace_L01 (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      ((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)))).toSection x) D) =
      (2 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)))).toSection x) D) := by
    rw [show (((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient g₀ g₀)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)))).toSection x) =
        (2 : ℝ) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient g₀ g₀)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 pairTracePermutation
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hsmul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [cometricDoublePairTraceCoefficient_apply g₀ g₀
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁).toSection x) D) =
      riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x D from rfl]
  rw [show riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x =
      riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁
        (smoothOrthoFrame (I := I) g₀ x) x from rfl]
  rw [riemannMixedBiContrFibFixedFrame_toModel (I := I) g₀ g₁
    (smoothOrthoFrame (I := I) g₀ x) x D v]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₁ x
    (![v 0, v 1,
      tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x b x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₀ x a x)] :
        Fin 4 → E)]
  simp
  ring

end CurvatureCoefficientDifferenceJetTower

end Spectral
end Analysis
end DifferentialGeometry

end
