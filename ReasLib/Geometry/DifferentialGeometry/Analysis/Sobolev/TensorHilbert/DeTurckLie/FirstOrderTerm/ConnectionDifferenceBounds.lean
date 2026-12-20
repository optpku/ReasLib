/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Retag
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.TameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.SymmetricCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open DifferentialGeometry.TensorMultilinear
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianMetric_inner_left_injective (g : SmoothRiemannianMetric I M) (x : M)
    {v w : TangentSpace I x} (h : ∀ u : TangentSpace I x, g.inner x v u = g.inner x w u) :
    v = w :=
  _root_.DifferentialGeometry.Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq g h

private def lieFirstOrderSharpModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (k : Fin (Module.finrank ℝ E)) : TangentSpace I x :=
  cometricLmodel (I := I) g₁ x
    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) ((Module.finBasis ℝ E).cDualBasis k))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem lieFirstOrder_cometric_collapse (g₁ : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) :
    ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) •
          lieFirstOrderSharpModel (I := I) g₁ x k = w := by
  classical
  refine riemannianMetric_inner_left_injective (I := I) g₁ x (fun u => ?_)
  rw [show g₁.inner x (∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) •
          lieFirstOrderSharpModel (I := I) g₁ x k) u =
      ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) *
        g₁.inner x (lieFirstOrderSharpModel (I := I) g₁ x k) u from by
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    rfl]
  have hdual : ∀ k : Fin (Module.finrank ℝ E),
      g₁.inner x (lieFirstOrderSharpModel (I := I) g₁ x k) u =
        ((Module.finBasis ℝ E).cDualBasis k)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := fun k =>
    cometricLmodel_covectorOfCLM_inner (I := I) g₁ x ((Module.finBasis ℝ E).cDualBasis k) u
  rw [Finset.sum_congr rfl fun k _ => by rw [hdual k]]
  have hcd : ∀ k : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis k)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x u) =
        (Module.finBasis ℝ E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x u) k := by
    intro k
    rw [show ((Module.finBasis ℝ E).cDualBasis k : E →L[ℝ] ℝ)
        = LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).dualBasis k) from rfl,
      LinearMap.coe_toContinuousLinearMap']
    exact Module.Basis.dualBasis_apply (Module.finBasis ℝ E) k
      (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
  rw [Finset.sum_congr rfl fun k _ => by rw [hcd k]]
  have hrepr : (u : TangentSpace I x) = ∑ k : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x u) k •
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k) := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using
      ((Module.finBasis ℝ E).sum_repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x u)).symm
  conv_rhs => rw [hrepr]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rw [smul_eq_mul, mul_comm]

def deTurckLieTraceCoeffPiece (g₀ g₁ : SmoothRiemannianMetric I M) (σ' : Equiv.Perm (Fin 4))
    (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2) : SmoothCcTensor g₀ 3 2 :=
  reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
      (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
      (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
    ρ

private def lieFirstOrderTraceArg (g₁ : SmoothRiemannianMetric I M) (σ' : Equiv.Perm (Fin 4)) (x : M)
    (m : Fin 2 → TangentSpace I x) (k : Fin (Module.finrank ℝ E)) : Fin 4 → E :=
  (Fin.cons
    (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (lieFirstOrderSharpModel (I := I) g₁ x k))
    (Fin.cons ((Module.finBasis ℝ E) k)
      (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)))) ∘ σ'

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieFirstOrderPiece_toModel (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2)
    (K : ∀ y : M, TangentSpace I y → TangentSpace I y → TangentSpace I y) (x : M)
    (hΨ : ∀ (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x),
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x) om) YZ =
        om (fun _ : Fin 1 => K x (YZ 0) (YZ 1)))
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ((Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 0)
            (Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 1)
              (fun _ : Fin 1 =>
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (K x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 2))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 3)))))) ∘ ρ) := by
  classical
  set D' : Tensor0SSpace 3 I x :=
    Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr ρ (Tensor0SBundle.Tensor0SSpace.toModel D))
    with hD'
  have happ : (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) D =
      deTurckLieTraceFib (I := I) g₁ σ' x
        (slotExtendPointwise (I := I) (M := M) 2 3 x
          (slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x)) D') := by
    rw [deTurckLieTraceCoeffPiece, reindexCoefficientInputSlots_toSection]
    rw [reindexCoefficientInputSlotsFiber_apply (I := I) 3 2 ρ x
      (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
          (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection
            x)
      D]
    rw [operatorFieldComposition_toSection]
    rw [ContinuousLinearMap.comp_apply]
    rw [deTurckLieTraceCoeff_toSection]
    rfl
  rw [happ]
  set U : Tensor0SSpace 4 I x :=
    slotExtendPointwise (I := I) (M := M) 2 3 x
      (slotExtendPointwise (I := I) (M := M) 1 2 x
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x)) D' with hU
  have htr : Tensor0SSpace.toModel (deTurckLieTraceFib (I := I) g₁ σ' x U)
      (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel U (lieFirstOrderTraceArg (I := I) g₁ σ' x m k) := by
    rw [show deTurckLieTraceFib (I := I) g₁ σ' x U =
        cometricDoubleTraceFib (I := I) g₁ 2 x (domDomCongrFibPerm (I := I) σ' x U) from rfl]
    rw [cometricDoubleTraceFib_toModel]
    rw [domDomCongrFibPerm_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
    rw [modelDoubleTrace_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  rw [htr]
  refine Finset.sum_congr rfl fun k _ => ?_
  set w : Fin 4 → E := lieFirstOrderTraceArg (I := I) g₁ σ' x m k with hw
  set D₂ : Tensor0SSpace 2 I x :=
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (w 0) with hD₂
  set om : Tensor0SSpace 1 I x :=
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D₂ (w 1) with hom
  set kE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x
    (K x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3))) with hkE
  calc Tensor0SSpace.toModel U w
      = Tensor0SSpace.toModel U (Fin.cons (w 0) (Matrix.vecTail w)) :=
        congrArg (Tensor0SSpace.toModel U) (Fin.cons_self_tail w).symm
    _ = Tensor0SSpace.toModel
          (slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x) D₂)
          (Matrix.vecTail w) := by
        rw [hU]
        exact slotExtendFib_apply_eval (I := I) (M := M) 2 3 x _ D' (w 0) (Matrix.vecTail w)
    _ = Tensor0SSpace.toModel
          (slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x) D₂)
          (Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) :=
        congrArg (Tensor0SSpace.toModel _) (Fin.cons_self_tail (Matrix.vecTail w)).symm
    _ = Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x) om)
          (Matrix.vecTail (Matrix.vecTail w)) := by
        exact slotExtendFib_apply_eval (I := I) (M := M) 1 2 x _ D₂ (Matrix.vecTail w 0)
          (Matrix.vecTail (Matrix.vecTail w))
    _ = om (fun _ : Fin 1 =>
          K x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3))) :=
        hΨ om (fun j : Fin 2 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (Matrix.vecTail (Matrix.vecTail w) j))
    _ = Tensor0SSpace.toModel om (fun _ : Fin 1 => kE) := rfl
    _ = Tensor0SSpace.toModel D₂ (Fin.cons (w 1) (fun _ : Fin 1 => kE)) := by
        rw [hom]
        exact tensor0S_curry_apply_eval (I := I) (M := M) (n := 1) D₂ (w 1) (fun _ : Fin 1 => kE)
    _ = Tensor0SSpace.toModel D' (Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin 1 => kE))) := by
        rw [hD₂]
        exact tensor0S_curry_apply_eval (I := I) (M := M) (n := 2) D' (w 0)
          (Fin.cons (w 1) (fun _ : Fin 1 => kE))
    _ = Tensor0SSpace.toModel D
          ((Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin 1 => kE))) ∘ ρ) := by
        rw [hD', Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
          ContinuousMultilinearMap.domDomCongr_apply]
        rfl
    _ = Tensor0SSpace.toModel D
          ((Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 0)
            (Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 1)
              (fun _ : Fin 1 =>
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (K x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 2))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 3)))))) ∘ ρ) := rfl

def deTurckLieFirstOrderBackgroundConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 1 2 :=
  SmoothCcTensor.retagEquiv g_bg g₀ 1 2 (connectionDifferenceSection g₁ g_bg)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckLieFirstOrderBackgroundConnectionDifference_toSection (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      connectionDifferenceFib (I := I) g₁ g_bg x := rfl

def deTurckLieFirstOrderBackgroundLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 3 :=
  SmoothCcTensor.retagEquiv g₁ g₀ 0 3 (metricLoweredConnectionDifferenceCoefficient g₁ g_bg)

def deTurckLieFirstOrderBackgroundCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ :
        Equiv.Perm (Fin 3))
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (sharpFlatEndoCc (I := I) g₀ g₁)

def lieFirstOrderRhoSlot0 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

def lieFirstOrderRhoSlot1 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

def lieFirstOrderSigmaA : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def lieFirstOrderSigmaASwap : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

def lieFirstOrderSigmaC : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

def lieFirstOrderSigmaCSwap : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

def lieFirstOrderSigmaD : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

def lieFirstOrderSigmaDSwap : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def lieFirstOrderSigmaESwap : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩

def lieFirstOrderSigmaF : Equiv.Perm (Fin 4) := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

def lieFirstOrderSigmaFSwap : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem lieFirstOrder_normSq_eq_integral (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g r s) :
    ‖W‖ ^ 2 = ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (W.toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [SmoothCcTensor.norm_def (I := I) (M := M) W,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r s W]

omit [NeZero (Module.finrank ℝ E)] in
theorem lieFirstOrder_normSq_iteratedCovGrad_raise_eq (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 (s + 2)) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g 1 (s + 1) i
        (cometricRaiseSlot0Field (I := I) (M := M) g s W)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g 0 (s + 2) i W‖ ^ 2 := by
  rw [lieFirstOrder_normSq_eq_integral, lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g s W i x

private theorem lieFirstOrder_traceHessianSlotPerm_inv_mul_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    traceHessianSlotPerm ((traceHessianSlotPerm⁻¹ * σ) j) = σ j := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem lieFirstOrder_dLTC_eq_reindex_traceHessian
    (g₀ g₁ : SmoothRiemannianMetric I M) (σ ρ : Equiv.Perm (Fin 4))
    (hcomp : ∀ j : Fin 4, traceHessianSlotPerm (ρ j) = σ j) :
    deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (traceHessianCoeff (I := I) (M := M) g₀ g₁) ρ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [deTurckLieTraceCoeff_toSection, reindexCoefficientInputSlots_toSection, traceHessianCoeff_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, deTurckLieTraceFib, traceHessianFib,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    domDomCongrFibPerm_apply, domDomCongrFib_apply,
    Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  have harg : ContinuousMultilinearMap.domDomCongr σ
      (Tensor0SBundle.Tensor0SSpace.toModel D) =
      ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
        (ContinuousMultilinearMap.domDomCongr ρ
          (Tensor0SBundle.Tensor0SSpace.toModel D)) := by
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousMultilinearMap.domDomCongr_apply]
    refine congrArg _ (funext fun j => ?_)
    rw [hcomp j]
  rw [harg]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieFirstOrder_riemannianFiberNormSq_dLTC_toSection_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x) := by
  rw [lieFirstOrder_dLTC_eq_reindex_traceHessian (I := I) (M := M) g₀ g₁ σ'
      (traceHessianSlotPerm⁻¹ * σ') (lieFirstOrder_traceHessianSlotPerm_inv_mul_apply σ'),
    reindexCoefficientInputSlots_toSection]
  exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 4 2 x
    (traceHessianSlotPerm⁻¹ * σ')
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x)

omit [NeZero (Module.finrank ℝ E)] in
theorem lieFirstOrder_normSq_iteratedCovGrad_dLTC_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 4 2 i (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ 4 2 i (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 := by
  rw [lieFirstOrder_dLTC_eq_reindex_traceHessian (I := I) (M := M) g₀ g₁ σ'
      (traceHessianSlotPerm⁻¹ * σ') (lieFirstOrder_traceHessianSlotPerm_inv_mul_apply σ')]
  rw [iteratedCovGrad_reindexCoefficientInputSlots, norm_reindexCoefficientInputSlots_eq]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatEndoCc_eq_sum_slotInsert (g₀ g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g₀ g₁ =
      slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  rw [Analysis.Spectral.sharpFlatEndoCc_eq_slotInsert g₀ g₁,
    Analysis.Spectral.metricComparisonEndomorphismField_eq_diff_add_self g₀ g₁ g₀]
  exact Geometry.Connection.slotInsertEndoCc_add g₀ 0 _ _

theorem lieFirstOrder_sharpFlat_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
            ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Km, hKm_nn, hKm⟩ :=
    DifferentialGeometry.Integral.Connection.grid_integral_ballUniform g₀ a ha_super hR (Nat.le_add_right a 2)
  set IdIns : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) with hIdIns_def
  obtain ⟨S0, hS0_nn, hS0⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 1 IdIns
  refine ⟨2 * Cb 0 + 2 * S0,
    fun i => ∑ q ∈ Finset.range (i + 1),
      (2 * (Cb q * Km q) + 2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2),
    by have := hCb_nn 0; linarith,
    fun i => Finset.sum_nonneg fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hCb_nn q) (hKm_nn q)))
      (mul_nonneg (by norm_num) (sq_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  set DiffIns : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hDiffIns_def
  have hdecomp : sharpFlatEndoCc (I := I) g₀ g₁ = DiffIns + IdIns :=
    sharpFlatEndoCc_eq_sum_slotInsert (I := I) (M := M) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro x
    have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (DiffIns.toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (IdIns.toSection x) := by
      rw [hdecomp]
      rw [show ((DiffIns + IdIns).toSection x) = DiffIns.toSection x + IdIns.toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 1 x _ _
    have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (DiffIns.toSection x) ≤ Cb 0 := by
      have h2 := hCb g₁ P htie hδ_le hδ0 hδ 0 x
      simp only [iteratedCovGrad_zero] at h2
      have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      rw [hgrid0, mul_one] at h2
      exact h2
    linarith [hsplit, hD0, hS0 x]
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ a := by have := Finset.mem_range.mp hq; omega
    obtain ⟨hgi, hgb⟩ := hKm P hPball q hq_le
    have hDq : ‖iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 ≤ Cb q * Km q := by
      have hint : MeasureTheory.Integrable
          (fun x => Cb q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        1 (1 + q) (iteratedCovGrad (I := I) g₀ 1 1 q DiffIns) _ hint
        (fun x => hCb g₁ P htie hδ_le hδ0 hδ q x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgb (hCb_nn q)
    have htri : ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ≤
        ‖iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ +
          ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ := by
      rw [hdecomp, iteratedCovGrad_add]
      exact norm_add_le _ _
    nlinarith only [htri, hDq,
      norm_nonneg (iteratedCovGrad (I := I) g₀ 1 1 q DiffIns),
      norm_nonneg (iteratedCovGrad (I := I) g₀ 1 1 q IdIns),
      norm_nonneg (iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)),
      sq_nonneg (‖iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ -
        ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖)]

theorem lieFirstOrder_connectionDifference_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 2 q (connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨ΛK, FK, hΛK_nn, hFK_nn, hK⟩ :=
    raisedKoszul_jet_bounds g₀ a ha_super hR
  obtain ⟨Λsf, Fsf, hΛsf_nn, hFsf_nn, hsf⟩ :=
    lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 1 1 2
  refine ⟨ΛK ^ 2 * Λsf,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λsf * FK q + ΛK ^ 2 * Fsf q)),
    mul_nonneg (sq_nonneg _) hΛsf_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2_nn q) (add_nonneg (mul_nonneg hΛsf_nn (hFK_nn q))
        (mul_nonneg (sq_nonneg _) (hFsf_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hKlow, hKsum⟩ := hK g₁ P htie hPball
  have hKsup := hKlow 0 (Nat.zero_le _)
  simp only [iteratedCovGrad_zero, Nat.add_zero] at hKsup
  obtain ⟨hsfsup, hsfsum⟩ := hsf g₁ P htie hδ_le hδ0 hδ hPball
  have hid : connectionDifferenceSection (I := I) g₁ g₀ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 (raisedKoszul (I := I) g₀ g₁)
        (sharpFlatEndoCc (I := I) g₀ g₁) :=
    connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀ g₁
  rw [hid]
  exact OperatorFieldCompositionJetBound.sum_le g₀ 1 1 2 a _ _ C2 hC2 (ΛK ^ 2) Λsf FK Fsf
    (sq_nonneg _) hΛsf_nn hKsup hsfsup (fun q hq => hKsum q (by omega)) hsfsum

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_cotangentToDual_map_add (x : M) (om : Tensor0SSpace 1 I x)
    (u v : TangentSpace I x) :
    cotangentToDual (I := I) (x := x) om (u + v) =
      cotangentToDual (I := I) (x := x) om u + cotangentToDual (I := I) (x := x) om v := by
  simp only [show ∀ w : TangentSpace I x, cotangentToDual (I := I) (x := x) om w =
      cotangentToDualLinear (I := I) (x := x) om w from fun w => rfl]
  exact map_add _ u v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_om_add (x : M) (om : Tensor0SSpace 1 I x) (u v : TangentSpace I x) :
    om (fun _ : Fin 1 => u + v) = om (fun _ : Fin 1 => u) + om (fun _ : Fin 1 => v) := by
  rw [← cotangentToDual_apply (I := I) om (u + v), ← cotangentToDual_apply (I := I) om u,
    ← cotangentToDual_apply (I := I) om v]
  exact lieFirstOrder_cotangentToDual_map_add (I := I) (M := M) x om u v

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieFirstOrder_connectionDifferenceBackground_decomp (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg =
      connectionDifferenceSection (I := I) g₁ g₀ + deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ g_bg := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show (connectionDifferenceSection (I := I) g₁ g₀ + deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ g_bg).toSection x =
      (connectionDifferenceSection (I := I) g₁ g₀).toSection x +
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ g_bg).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [deTurckLieFirstOrderBackgroundConnectionDifference_toSection, connectionDifferenceSection_toSection,
    show (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ g_bg).toSection x =
      connectionDifferenceFib (I := I) g₀ g_bg x from rfl]
  refine tensorRSSpace_ext 1 2 x (fun om => ?_)
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      (connectionDifferenceFib (I := I) g₁ g₀ x + connectionDifferenceFib (I := I) g₀ g_bg x : TensorRSSpace 1 2 I x)) om) =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) om +
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₀ g_bg x) om from rfl]
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g_bg x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) om +
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₀ g_bg x) om) YZ
  rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq,
    Tensor0SSpace.eval_eq]
  rw [connectionDifferenceFib_apply_eval, connectionDifferenceFib_apply_eval, connectionDifferenceFib_apply_eval]
  rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (YZ 0) (YZ 1) =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) +
        PDE.DeTurck.connectionDifference (I := I) g₀ g_bg x (YZ 0) (YZ 1) from
    PDE.DeTurck.connectionDifference_cocycle (I := I) g₀ g₁ g_bg x (YZ 0) (YZ 1)]
  exact lieFirstOrder_om_add (I := I) (M := M) x om _ _

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieFirstOrder_riemannianFiberNormSq_toSection_add_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r s x ((A + B).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g r s x (A.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x (B.toSection x) := by
  rw [show (A + B).toSection x = A.toSection x + B.toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  exact riemannianFiberNormSq_add_le (I := I) (M := M) g r s x _ _

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieFirstOrder_normSq_iteratedCovGrad_add_le (g : SmoothRiemannianMetric I M) (r s q : ℕ)
    (A B : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r s q (A + B)‖ ^ 2 ≤
      2 * ‖iteratedCovGrad (I := I) g r s q A‖ ^ 2 +
        2 * ‖iteratedCovGrad (I := I) g r s q B‖ ^ 2 := by
  have htri : ‖iteratedCovGrad (I := I) g r s q (A + B)‖ ≤
      ‖iteratedCovGrad (I := I) g r s q A‖ + ‖iteratedCovGrad (I := I) g r s q B‖ := by
    rw [iteratedCovGrad_add]
    exact norm_add_le _ _
  nlinarith [htri, norm_nonneg (iteratedCovGrad (I := I) g r s q (A + B)),
    norm_nonneg (iteratedCovGrad (I := I) g r s q A),
    norm_nonneg (iteratedCovGrad (I := I) g r s q B),
    sq_nonneg (‖iteratedCovGrad (I := I) g r s q A‖ - ‖iteratedCovGrad (I := I) g r s q B‖)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (l : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 3 4 l
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x) := by
  have houter := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
    (slotExtend (I := I) (M := M) g₀ 1 2 Ψ) l x
  have hinner := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2 Ψ l x
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 3 4 l
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x)
      ≤ (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 3 l
              (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x) := houter
    _ ≤ (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x)) :=
        mul_le_mul_of_nonneg_left hinner hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x) := by ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((slotExtend (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Ψ.toSection x) := by
  have h := lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ Ψ 0 x
  simpa only [iteratedCovGrad_zero] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem lieFirstOrder_normSq_iteratedCovGrad_sE2_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (l : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 3 4 l
        (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * ‖iteratedCovGrad (I := I) g₀ 1 2 l Ψ‖ ^ 2 := by
  rw [lieFirstOrder_normSq_eq_integral, lieFirstOrder_normSq_eq_integral]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono ?_ ?_ (fun x => lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le
    (I := I) (M := M) g₀ Ψ l x)
  · exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (4 + l)
      (iteratedCovGrad (I := I) g₀ 3 4 l
        (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
  · exact (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 1 (2 + l)
      (iteratedCovGrad (I := I) g₀ 1 2 l Ψ)).const_mul _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lieFirstOrder_piece_riemannianFiberNormSq_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x) *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Ψ.toSection x)) := by
  have hdef : deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
          (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
        ρ := rfl
  rw [hdef, reindexCoefficientInputSlots_toSection]
  rw [riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 3 2 x ρ
    (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
        (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x)]
  rw [operatorFieldComposition_toSection]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 3 4 2 x
    (show TensorRSSpace 4 2 I x from
      (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x)
    (show TensorRSSpace 3 4 I x from
      (slotExtend (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 2 x _)
  exact lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ Ψ x

end DifferentialGeometry.Analysis.Sobolev

end
