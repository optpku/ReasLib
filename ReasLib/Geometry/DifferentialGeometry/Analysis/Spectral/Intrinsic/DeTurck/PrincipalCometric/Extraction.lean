/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Algebra.BigOperators.Tuple
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.RoughLaplacianCometricTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.DifferentiatedTower
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound

open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply fiberNormSqComponent fiberNormSqComponent_add fiberNormSqComponent_smul
    riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_sum_componentRS_sq
    riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero
    tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_le_sq_of_sqrt_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : Real.sqrt y ≤ r) : y ≤ r ^ 2 := by
  nlinarith [Real.sqrt_nonneg y, Real.sq_sqrt hy, h, hr]

private lemma real_split_pair_bound {S AB A B C : ℝ}
    (h1 : S ≤ 2 * AB + 2 * C) (h2 : AB ≤ 2 * A + 2 * B)
    (hA : A = C) (hB : B = C) : S ≤ 4 * C + 4 * C + 2 * C := by
  rw [hA, hB] at h2
  linarith

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (φ : E →L[ℝ] ℝ) :
    cometricLmodel (I := I) g₁ x (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)
        - cometricLmodel (I := I) g₀ x (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (cometricLmodel (I := I) g₀ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)))) := by
  rw [cometricLmodel_eq_metricComparisonEndomorphism g₀ g₁,
    metricComparisonEndomorphism_eq_diff_add_id, map_add,
    ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceCoefficient_operatorFieldApplication_sub_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (pureTrace g₀ g₁ 2) W) x v
      - unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (pureTrace g₀ g₀ 2) W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  classical
  rw [cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian (I := I) (M := M) g₀ g₁ W x v,
    cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian (I := I) (M := M) g₀ g₀ W x v]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  set rest : Fin 3 → E := Fin.cons ((Module.finBasis ℝ E) k) v with hrest
  set f : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    unitModel (I := I) (M := M) g₀ 4 W x with hf
  have hcons : ∀ z : E,
      unitModel (I := I) (M := M) g₀ 4 W x
        (Fin.cons z (Fin.cons ((Module.finBasis ℝ E) k) v)) =
          f (Fin.cons z rest) := fun z => rfl
  have hslot0 : ∀ a b : E,
      f (Fin.cons a rest) - f (Fin.cons b rest) = f (Fin.cons (a - b) rest) := by
    intro a b
    have hcurry : ∀ z : E,
        f (Fin.cons z rest)
          = ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 4 => E) ℝ) f
              z) rest := by
      intro z; rw [continuousMultilinearCurryLeftEquiv_apply]
    rw [hcurry a, hcurry b, hcurry (a - b)]
    rw [map_sub, sub_apply]
  have hkey : unitModel (I := I) (M := M) g₀ 4 W x
        (Fin.cons (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v))
        - unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons (cometricLmodel (I := I) g₀ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v))
      = unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
    rw [hcons (cometricLmodel (I := I) g₁ x _), hcons (cometricLmodel (I := I) g₀ x _),
      hcons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm _))), hslot0]
    rw [cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
      ((Module.finBasis ℝ E).cDualBasis k)]
  exact hkey

omit [SigmaCompactSpace M] in
theorem connLapCometric_g1_sub_g0_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (pureTrace g₀ g₁ 2)
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v
      - unitModel (I := I) (M := M) g₀ 2 (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  have hg₀ : unitModel (I := I) (M := M) g₀ 2
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (pureTrace g₀ g₀ 2)
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace (I := I) g₀ S x
        (fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j))
  rw [hg₀]
  exact cometricDoubleTraceCoefficient_operatorFieldApplication_sub_eq_gInvDiffContraction (I := I) (M := M) g₀ g₁
    (iteratedCovGrad (I := I) g₀ 0 2 2 S) x v

def deTurckPrincipalCometricCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 :=
  pureTrace g₀ g₁ 2
    - pureTrace g₀ g₀ 2

def deTurckPrincipalCometricTerm (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 2 :=
  operatorFieldApply (I := I) (M := M) g₀ 4 2
    (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (iteratedCovGrad (I := I) g₀ 0 2 2 S)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma unitModel_operatorFieldApplication_sub_distrib
    (g₀ : SmoothRiemannianMetric I M) (Φ₁ Φ₂ : SmoothCcTensor g₀ 4 2)
    (W : SmoothCcTensor g₀ 0 4) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 (Φ₁ - Φ₂) W) x v =
      unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₁ W) x v
        - unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂ W) x
          v := by
  rw [operatorFieldApplication_sub_left (I := I) (M := M) g₀ 4 2]
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SSpace.toModel_sub, sub_apply]

omit [SigmaCompactSpace M] in
theorem deTurckPrincipalCometricTerm_unitModel_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2 (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  classical
  rw [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    unitModel_operatorFieldApplication_sub_distrib (I := I) (M := M) g₀
      (pureTrace g₀ g₁ 2)
      (pureTrace g₀ g₀ 2)
      (iteratedCovGrad (I := I) g₀ 0 2 2 S) x v]
  have hg0 : unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (pureTrace g₀ g₀ 2)
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v
      = unitModel (I := I) (M := M) g₀ 2 (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v :=
    (by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace (I := I) g₀ S x
          (fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j))).symm)
  rw [hg0]
  exact connLapCometric_g1_sub_g0_eq_gInvDiffContraction (I := I) (M := M) g₀ g₁ S x v

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckPrincipalCometricCoeff_toSection_clm_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) =
      cometricDoubleTraceFib (I := I) g₁ 2 x - cometricDoubleTraceFib (I := I) g₀ 2 x := by
  rw [deTurckPrincipalCometricCoeff, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply]
  rw [pureTrace_toSection g₀ g₁,
    pureTrace_toSection g₀ g₀]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma deTurckCoeff_toModel_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (w : Tensor0SSpace 4 I x) (m : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) w) m =
      ∑ k : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel w)
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons (((Module.finBasis ℝ E) k : E)) m)) := by
  classical
  rw [deTurckPrincipalCometricCoeff_toSection_clm_eq (I := I) (M := M) g₀ g₁ x,
    sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply,
    cometricDoubleTraceFib_toModel, cometricDoubleTraceFib_toModel,
    modelDoubleTrace_apply, modelDoubleTrace_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  set wm : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ := Tensor0SSpace.toModel w with hwm
  set tail : Fin 3 → E := Fin.cons (((Module.finBasis ℝ E) k : E)) m with htail
  have hcurry : ∀ z : E,
      wm (Fin.cons z tail)
        = ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 4 => E) ℝ) wm
            z) tail := by
    intro z; rw [continuousMultilinearCurryLeftEquiv_apply]
  rw [hcurry (cometricLmodel (I := I) g₁ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))),
    hcurry (cometricLmodel (I := I) g₀ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))),
    hcurry (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (cometricLmodel (I := I) g₀ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))))))]
  rw [← sub_apply, ← map_sub]
  rw [cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
    ((Module.finBasis ℝ E).cDualBasis k)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ =
      DifferentialGeometry.Analysis.Spectral.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
        (pureTrace g₀ g₀ 2)
        (DifferentialGeometry.Geometry.Connection.slotInsertEndoCc (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  rw [deTurckPrincipalCometricCoeff, pureTrace_split g₀ g₁, add_sub_cancel_right]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma cometricLmodel_covOf_g0flat_eq (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    cometricLmodel (I := I) g₀ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((g₀.inner x v).comp
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply DifferentialGeometry.Geometry.Operator.metricFlatLinear_injective (I := I) g₀ x
  apply LinearMap.ext
  intro u
  simp only [DifferentialGeometry.Geometry.Operator.metricFlatLinear_apply]
  refine (cometricLmodel_covectorOfCLM_inner g₀ x
    ((g₀.inner x v).comp (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)
    u).trans ?_
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg (g₀.inner x v)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma flatRecon_eq_basisVec (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (b : Fin n) :
    ∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) •
          cometricLmodel (I := I) g₀ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (e b) := by
  classical
  have hsmul : ∀ k : Fin (Module.finrank ℝ E),
      (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        ((Module.finBasis ℝ E) k)) : ℝ) •
          cometricLmodel (I := I) g₀ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))
        = cometricLmodel (I := I) g₀ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)) : ℝ) •
                ((Module.finBasis ℝ E).cDualBasis k))) := by
    intro k
    rw [map_smul, map_smul]
  rw [Finset.sum_congr rfl (fun k _ => hsmul k)]
  rw [← map_sum, ← map_sum]
  have hcoe : ∀ k : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis k)
        = LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k) := by
    intro k
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) k
  have hsum : (∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) •
          ((Module.finBasis ℝ E).cDualBasis k))
      = (g₀.inner x (e b)).comp
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap := by
    have hrepr := cdual_sum_repr (Module.finBasis ℝ E)
      ((g₀.inner x (e b)).comp
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)
    refine Eq.trans ?_ hrepr
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hcoe k]
    congr 1
  rw [hsum]
  exact cometricLmodel_covOf_g0flat_eq (I := I) g₀ x (e b)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma deTurckCoeff_component_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 4 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) n e K J =
      g₀.inner x (e (K 0)) (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (K 1))) *
        ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0)) := by
  classical
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x)
          (coframeS (I := I) (M := M) g₀ x 4 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := rfl
  rw [hcomp, deTurckCoeff_toModel_eq (I := I) (M := M) g₀ g₁ x
    (coframeS (I := I) (M := M) g₀ x 4 e K)
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))]
  set Rk : Fin (Module.finrank ℝ E) → TangentSpace I x := fun k =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (cometricLmodel (I := I) g₀ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))) with hRk
  set Λ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x with hΛ
  have hk : ∀ k : Fin (Module.finrank ℝ E),
      (Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 4 e K))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ (Rk k)))
            (Fin.cons (((Module.finBasis ℝ E) k : E))
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J j)))))
        = g₀.inner x (e (K 0)) (Λ (Rk k))
          * g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k))
          * ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0)) := by
    intro k
    have hcf : (Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 4 e K))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ (Rk k)))
            (Fin.cons (((Module.finBasis ℝ E) k : E))
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J j)))))
        = coframeS (I := I) (M := M) g₀ x 4 e K
            (Fin.cons ((Λ (Rk k)) : TangentSpace I x)
              (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k))
                (fun j => (e (J j) : TangentSpace I x)))) := rfl
    rw [hcf, coframeS_apply, Fin.prod_univ_four]
    change g₀.inner x (e (K 0)) (Λ (Rk k))
          * g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k))
          * g₀.inner x (e (K 2)) (e (J 0))
          * g₀.inner x (e (K 3)) (e (J 1))
        = _
    rw [horth (K 2) (J 0), horth (K 3) (J 1)]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hk k)]
  rw [← Finset.sum_mul]
  congr 1
  have hpull : g₀.inner x (e (K 0)) (Λ
          (∑ k : Fin (Module.finrank ℝ E),
            (g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) : ℝ) • Rk k))
      = ∑ k : Fin (Module.finrank ℝ E),
          g₀.inner x (e (K 0)) (Λ (Rk k)) *
            g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hflat : (∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) • Rk k) = e (K 1) := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    rw [map_sum]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
      (flatRecon_eq_basisVec (I := I) g₀ x e (K 1))
    rw [map_smul, hRk, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hpull, hflat]

private lemma deTurckCoeff_componentSqSum_eq (n : ℕ) (f : Fin n → Fin n → ℝ) :
    (∑ K : Fin 4 → Fin n, ∑ J : Fin 2 → Fin n,
      (f (K 0) (K 1) *
        ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2)
      = (n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (f a b) ^ 2 := by
  classical
  have hJcollapse : ∀ K : Fin 4 → Fin n,
      (∑ J : Fin 2 → Fin n,
        (f (K 0) (K 1) *
          ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2)
        = (f (K 0) (K 1)) ^ 2 := by
    intro K
    rw [Fintype.sum_fin_two]
    change (∑ a, ∑ b, (f (K 0) (K 1) *
      ((if K 2 = a then (1 : ℝ) else 0) * (if K 3 = b then (1 : ℝ) else 0))) ^ 2) = _
    simp [mul_ite]
  simp_rw [hJcollapse]
  rw [Fintype.sum_fin_four]
  simp [sq, mul_assoc, ← Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
/-- A unit-vector estimate for the difference of metric comparisons bounds the
principal contraction on covariant two-tensors. -/
theorem riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le_of_unit
    (g₀ ga gb : SmoothRiemannianMetric I M) (x : M) {r : ℝ}
    (h : ∀ v : TangentSpace I x, g₀.inner x v v = 1 →
      let w := metricComparisonDifferenceEndomorphism g₀ ga x v -
        metricComparisonDifferenceEndomorphism g₀ gb x v
      g₀.inner x w w ≤ r ^ 2) :
    riemannianFiberNormSq g₀ 4 2 x
        ((deTurckPrincipalCometricCoeff g₀ ga -
          deTurckPrincipalCometricCoeff g₀ gb).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2 := by
  classical
  set Λ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    metricComparisonDifferenceEndomorphism g₀ ga x - metricComparisonDifferenceEndomorphism g₀ gb x with hΛ
  obtain ⟨n, e, _, hn, _, horth, hpar, _, hrepr⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum g₀ 4 2 x
  have hnE : (n : ℝ) = (Module.finrank ℝ E : ℝ) := by rw [hn]; rfl
  have hsec : (deTurckPrincipalCometricCoeff g₀ ga
        - deTurckPrincipalCometricCoeff g₀ gb).toSection x =
      (deTurckPrincipalCometricCoeff g₀ ga).toSection x
        - (deTurckPrincipalCometricCoeff g₀ gb).toSection x := by
    rw [SmoothCcTensor.toSection_sub]; rfl
  rw [hsec]
  rw [riemannianFiberNormSq_eq_sum_componentRS_sq g₀ x 4 2 e hrepr
    (show TensorRSSpace 4 2 I x from
      (deTurckPrincipalCometricCoeff g₀ ga).toSection x
        - (deTurckPrincipalCometricCoeff g₀ gb).toSection x)]
  have hcompsub : ∀ (K : Fin 4 → Fin n) (J : Fin 2 → Fin n),
      fiberNormSqComponent g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff g₀ ga).toSection x
              - (deTurckPrincipalCometricCoeff g₀ gb).toSection x) n e K J =
        fiberNormSqComponent g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff g₀ ga).toSection x) n e K J
        - fiberNormSqComponent g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff g₀ gb).toSection x) n e K J := by
    intro K J
    rw [show ((deTurckPrincipalCometricCoeff g₀ ga).toSection x
          - (deTurckPrincipalCometricCoeff g₀ gb).toSection x :
            TensorRSSpace 4 2 I x)
        = (deTurckPrincipalCometricCoeff g₀ ga).toSection x
          + (-1 : ℝ) • (deTurckPrincipalCometricCoeff g₀ gb).toSection x from
      by rw [neg_one_smul]; exact sub_eq_add_neg _ _]
    rw [fiberNormSqComponent_add, fiberNormSqComponent_smul]
    ring
  have hcompsq : ∀ (K : Fin 4 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff g₀ ga).toSection x
              - (deTurckPrincipalCometricCoeff g₀ gb).toSection x)
          n e K J) ^ 2
        = (g₀.inner x (e (K 0)) (Λ (e (K 1))) *
            ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2 := by
    intro K J
    rw [hcompsub K J, deTurckCoeff_component_eq g₀ ga x e horth K J,
      deTurckCoeff_component_eq g₀ gb x e horth K J, hΛ,
      sub_apply, map_sub]
    ring
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => hcompsq K J))]
  rw [deTurckCoeff_componentSqSum_eq n (fun a b => g₀.inner x (e a) (Λ (e b)))]
  have hper : ∀ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) ≤ r ^ 2 := by
    intro b
    exact h (e b) (by rw [horth b b]; simp)
  have hParseval : ∀ b : Fin n,
      (∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2) = g₀.inner x (Λ (e b)) (Λ (e b)) := by
    intro b
    have hpb := hpar (Λ (e b))
    refine hpb ▸ ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [g₀.symm x (e a) (Λ (e b))]
  have hAB : (∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
      ≤ (n : ℝ) * r ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ b : Fin n, ∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
        = ∑ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) :=
          Finset.sum_congr rfl (fun b _ => hParseval b)
      _ ≤ ∑ _b : Fin n, r ^ 2 := Finset.sum_le_sum (fun b _ => hper b)
      _ = (n : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2
      ≤ (n : ℝ) ^ 2 * ((n : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_left hAB hn_nn
    _ = (Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2 := by rw [← hnE]; ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) g₀ h δ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δ / (1 - δ)) ^ 2 := by
  have hzero : deTurckPrincipalCometricCoeff g₀ g₀ = 0 := sub_self _
  rw [← sub_zero (deTurckPrincipalCometricCoeff g₀ g₁), ← hzero]
  apply riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le_of_unit
  intro v hv
  dsimp only
  rw [metricComparisonDifferenceEndomorphism_self, sub_zero]
  have hsqrt := sqrt_inner_metricComparisonDifferenceEndomorphism_le
    g₀ g₁ h htie hδ_lt hδ_nn hδ x v
  rw [hv, Real.sqrt_one, mul_one] at hsqrt
  exact real_le_sq_of_sqrt_le (DifferentialGeometry.metric_inner_self_nonneg g₀ x _)
    (div_nonneg hδ_nn (by linarith)) hsqrt

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_deTurckPrincipalCometricTerm_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) g₀ h δ) (S : SmoothCcTensor g₀ 0 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δ / (1 - δ)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x) := by
  have hcomp := riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 4 2 x
    (show TensorRSSpace 4 2 I x from
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x)
    (show TensorRSSpace 0 4 I x from
      (iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x)
  have harm_sec : (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S).toSection x =
      (show TensorRSSpace 0 2 I x from
        (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x)) := by
    rw [deTurckPrincipalCometricTerm,
      operatorFieldApplication_toSection (I := I) (M := M) g₀ 4 2
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x]
  rw [harm_sec]
  refine hcomp.trans ?_
  have hcoeff := riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le
    (I := I) (M := M) g₀ g₁ h htie hδ_lt hδ_nn hδ x
  have hW_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 4 x _
  exact mul_le_mul_of_nonneg_right hcoeff hW_nn

omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciPrincipalCoefficientDoubleTraceModel_reindex
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        (modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D) m
          + modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D)
              (fun j : Fin 2 => m ((Equiv.swap (0 : Fin 2) 1) j))
          - modelDoubleTrace (E := E) 2 L D m) := by
  rw [ricciPrincipalCoefficientDoubleTraceModel, smul_apply,
    smul_apply, smul_eq_mul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
/-- In an arbitrary reference metric, twice the Ricci principal symbol is
the sum of the two Koszul contractions minus the pure trace. -/
theorem ricciDeTurckPrincipalCoefficient_add_self_eq_reindex
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciDeTurckPrincipalCoefficient g₀ g₁ + ricciDeTurckPrincipalCoefficient g₀ g₁ =
      reindexCoefficientInputSlots g₀ 4 2 (pureTrace g₀ g₁ 2) koszulDoubleTraceSlotPerm +
        reindexCoefficientInputSlots g₀ 4 2
          (rsDomDomCongrSection g₀ 4 2 (Equiv.swap (0 : Fin 2) 1)
            (pureTrace g₀ g₁ 2)) koszulDoubleTraceSlotPerm -
        pureTrace g₀ g₁ 2 := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 4 2 x (fun w => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, Tensor0SSpace.toModel_add, add_apply]
  rw [ricciDeTurckPrincipalCoefficient_toSection,
    ricciDeTurckPrincipalCoefficientFiber_toModel,
    ricciPrincipalCoefficientDoubleTraceModel_reindex]
  rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add, ContMDiffSection.coe_sub,
    ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply, sub_apply,
    add_apply, Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_add,
    sub_apply, add_apply]
  simp only [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply, rsDomDomCongrSection_toSection,
    toModel_rsDomDomCongr_apply, pureTrace_toSection, cometricDoubleTraceFib_toModel,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
        + (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀) =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) koszulDoubleTraceSlotPerm
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1)
              (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)) koszulDoubleTraceSlotPerm
        - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ := by
  rw [sub_add_sub_comm, ricciDeTurckPrincipalCoefficient_add_self_eq_reindex,
    ricciDeTurckPrincipalCoefficient_add_self_eq_reindex, deTurckPrincipalCometricCoeff,
    reindexCoefficientInputSlots_sub, rsDomDomCongr_sub, reindexCoefficientInputSlots_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricci_sub_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)).toSection x) ≤
      (10 / 4 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) := by
  classical
  set R3 := deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ with hR3
  set R1 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R3 koszulDoubleTraceSlotPerm with hR1
  set R2 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
    (rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1) R3)
    koszulDoubleTraceSlotPerm with hR2
  set A := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
    - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀ with hA
  have hid : A + A = R1 + R2 - R3 := by
    rw [hA, hR1, hR2, hR3]
    exact ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
      (I := I) (M := M) g₀ g₁
  have hiter : iteratedCovGrad (I := I) g₀ 4 2 i A + iteratedCovGrad (I := I) g₀ 4 2 i A =
      iteratedCovGrad (I := I) g₀ 4 2 i R1 + iteratedCovGrad (I := I) g₀ 4 2 i R2
        - iteratedCovGrad (I := I) g₀ 4 2 i R3 := by
    rw [← iteratedCovGrad_add, hid, iteratedCovGrad_sub, iteratedCovGrad_add]
  have hsec : (iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x
        + (iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x =
      (iteratedCovGrad (I := I) g₀ 4 2 i R1).toSection x
        + (iteratedCovGrad (I := I) g₀ 4 2 i R2).toSection x
        - (iteratedCovGrad (I := I) g₀ 4 2 i R3).toSection x := by
    have hcg := congrArg (fun T : SmoothCcTensor g₀ 4 (2 + i) =>
      (T.toSection x : TensorRSSpace 4 (2 + i) I x)) hiter
    simpa only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply] using hcg
  set PA0 := (iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x with hPA0
  set PA := (iteratedCovGrad (I := I) g₀ 4 2 i R1).toSection x with hPA
  set PB := (iteratedCovGrad (I := I) g₀ 4 2 i R2).toSection x with hPB
  set PC := (iteratedCovGrad (I := I) g₀ 4 2 i R3).toSection x with hPC
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [hPA, hPC, hR1]
    exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2 R3
      koszulDoubleTraceSlotPerm i x
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PB =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [hPB, hPC, hR2]
    exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 4 2
      koszulDoubleTraceSlotPerm
      (Equiv.swap (0 : Fin 2) 1) R3 i x
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    have hh := DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 4 (2 + i) x (-1 : ℝ) PC
    rw [neg_one_smul] at hh
    rw [hh]; norm_num
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (PA + PB - PC) ≤
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC
        + 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC
        + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_split_pair_bound h1 h2 hbA hbB
  have hlhs4 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (PA0 + PA0) =
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA0 := by
    rw [show PA0 + PA0 = (2 : ℝ) • PA0 from (two_smul ℝ PA0).symm,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    norm_num
  have hkey : 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA0 ≤
      10 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [← hlhs4, hsec]
    linarith [hsum]
  linarith [hkey, riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (2 + i) x PC]

omit [SigmaCompactSpace M] in
theorem ricci_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g₀ 4 (2 + i) x ((iteratedCovGrad g₀ 4 2 i
      (ricciDeTurckPrincipalCoefficient g₀ g₁ -
        ricciDeTurckPrincipalCoefficient g₀ g₀)).toSection x) ≤
    (10 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) ^ 3 * riemannianFiberNormSq g₀ 2 (2 + i) x
      ((iteratedCovGrad g₀ 2 2 i (inverseMetricDifferenceSlotCoefficient g₀ g₁)).toSection x) := by
  rw [mul_assoc]
  exact (ricci_sub_riemannianFiberNormSq g₀ g₁ i x).trans
    (mul_le_mul_of_nonneg_left (riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g₀ g₁ 2 i x) (by norm_num))

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
