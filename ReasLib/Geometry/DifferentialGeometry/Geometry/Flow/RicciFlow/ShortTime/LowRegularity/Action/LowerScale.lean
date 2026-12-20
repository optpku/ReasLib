/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.MetricPath
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.QuadraticJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.ContractionBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CurvatureMonomialJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.PathIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.Field
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.Splitting
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Composition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.TensorFamily
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.TraceRadiusFreeBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.RadiusFreeDifference
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.RicciConnectionDifferenceFirstOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.DeTurckLieFirstOrderBounds

/-!
# Lower-order Ricci–DeTurck action

The connection difference splits into low-order and principal coefficients.
Applying the transposed contractions along the metric perturbation path
gives a common zero-, first- and second-order action for the energy and
pairing estimates. The splitting is independent of Sobolev bounds.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open LieCorrectionZeroFiberOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]

namespace RicciDeTurckLowOrder

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem zero_eq_unit (x : M) (D : Tensor0SSpace 0 I x) :
    D = (Tensor0SNabla.tensor0Iso I M x D) •
      unitTensor (I := I) (M := M) x := by
  classical
  have hunit :
      Tensor0SNabla.tensor0Iso I M x
          (unitTensor (I := I) (M := M) x) = (1 : ℝ) := by
    have h := Tensor0SNabla.scalarFn_unitZero (I := I) (M := M)
    have hx := congrFun h x
    simpa [Tensor0SNabla.scalarFn_apply, unitTensor] using hx
  apply (Tensor0SNabla.tensor0Iso I M x).injective
  rw [map_smul, hunit, smul_eq_mul, mul_one]

def koszulOperator
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  (1 / 2 : ℝ) •
    (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
      permCoeff (I := I) (M := M) g (finRotate 3) -
      permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit sigmaCompactSpace in
theorem koszulOperator_apply_covGrad
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (koszulOperator (I := I) (M := M) g)
        (covGrad (I := I) (M := M) g 0 2 T) =
      koszulCovecCc (I := I) g T := by
  have hs := ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  rw [koszulOperator, operatorFieldComposition_smul_left, operatorFieldComposition_sub_left,
    operatorFieldComposition_add_left, operatorFieldComposition_permCoeff_zero, operatorFieldComposition_permCoeff_zero, operatorFieldComposition_permCoeff_zero]
  rw [koszulCovecCc, ccTensor02SymmCovGrad3, hs]

def metricConnectionDifferenceLoweringCoefficient
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g (finRotate 3).symm)
    (koszulOperator (I := I) (M := M) g)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricConnectionDifferenceLoweringCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
        (covGrad (I := I) (M := M) g 0 2 T) =
      metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g := by
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, metricConnectionDifferenceLoweringCoefficient, ← operatorFieldApplication_assoc]
  rw [show operatorFieldApply (I := I) (M := M) g 3 3
      (koszulOperator (I := I) (M := M) g)
      (covGrad (I := I) (M := M) g 0 2 T) =
        koszulCovecCc (I := I) g T by
      rw [← operatorFieldComposition_zero_eq_operatorFieldApply]
      exact koszulOperator_apply_covGrad (I := I) (M := M) g T hT]
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_permCoeff_zero]
  exact (metricConnectionDifferenceLoweredCoefficient_self_eq_koszulCovecCc (I := I) (M := M) g gm T htie).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem raised_inner
    (g gm : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    gm.inner x (metricComparisonEndomorphismField (I := I) (M := M) g gm x v) w =
      g.inner x v w := by
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply]
  rw [inverseMetricSharpFib_inner (I := I) gm x
    (g0FlatCLM (I := I) g x v) w]
  rw [show cotangentToDualLinear (I := I) (x := x)
      (g0FlatCLM (I := I) g x v) w =
        cotangentToDual (I := I) (x := x)
          (g0FlatCLM (I := I) g x v) w from rfl]
  rw [cotangentToDual_g0FlatCLM]
def connectionDifferenceLowOrderPermutation : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def connectionDifferenceLowOrderOperator
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g gm))
      (koszulOperator (I := I) (M := M) g))

omit [NeZero (Module.finrank ℝ E)] in
/-- The Koszul formula uses three isometric permutations, scaled by one half.
This controls the low-order operator and its difference by the same constant.
The estimate has no dependence on the order of the jet. -/
theorem covariantJetNormSq_connectionDifferenceKernel_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) (D : SmoothCcTensor g 3 3) :
    covariantJetNormSq g m
      (ccOperatorFieldComp g 3 3 3 (permCoeff g connectionDifferenceLowOrderPermutation)
        (ccOperatorFieldComp g 3 3 3 D (koszulOperator g))) ≤
      9 / 4 * covariantJetNormSq g m D := by
  let P (e : Equiv.Perm (Fin 3)) := reindexCoefficientInputSlots g 3 3 D e
  let σ := Equiv.swap (0 : Fin 3) 2
  let ρ := Equiv.swap (1 : Fin 3) 2
  have h := covariantJetNormSq_sum_le_card_mul_sum g m Finset.univ
    ![P σ, P (finRotate 3), -P ρ]
  simp [Fin.sum_univ_succ, P, covariantJetNormSq_neg,
    covariantJetNormSq_reindexCoefficientInputSlots, ← add_assoc] at h
  rw [covariantJetNormSq_comp_permCoeff, koszulOperator, operatorFieldComposition_smul_right,
    operatorFieldComposition_sub_right, operatorFieldComposition_add_right, covariantJetNormSq_smul]
  simp only [operatorFieldComposition_permCoeff_right, sub_eq_add_neg]
  dsimp only [σ, ρ] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLower_unit
    (g gm : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 3 → E) :
    unitModel (I := I) (M := M) g 3
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) x v =
      g.inner x (PDE.DeTurck.connectionDifference (I := I) gm g x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) := by
  have h := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.connectionDifferenceLoweredCc_unitModel_apply_tangent (I := I) (M := M) g gm x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit sigmaCompactSpace in
omit [NeZero (Module.finrank ℝ E)] in
private theorem koszulCc_unitModel_eq_connectionDifference_inner
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g 3 (koszulCovecCc (I := I) g T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      gm.inner x (PDE.DeTurck.connectionDifference (I := I) gm g x a b) c := by
  rw [koszulCovecCc_unitModel (I := I) g T x a b c]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm
    (I := I) g gm T htie x a b c]
  rfl

omit sigmaCompactSpace in
omit [NeZero (Module.finrank ℝ E)] in
private theorem connLowerK
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    operatorFieldApply (I := I) (M := M) g 3 3
        (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
        (operatorFieldApply (I := I) (M := M) g 3 3
          (slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))
          (koszulCovecCc (I := I) g T)) =
      metricLoweredConnectionDifferenceCoefficient (I := I) g gm := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_permCoeff_zero]
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hv :
      (fun i => v (connectionDifferenceLowOrderPermutation i)) = ![v 2, v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    slotInsertEndoCc_toSection, slotInsertEndomorphism_apply_eval]
  have hu :
      Function.update (![v 2, v 0, v 1] : Fin 3 → E) 0
          (tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gm x)
            ((![v 2, v 0, v 1] : Fin 3 → E) 0)) =
        ![tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v 2),
          v 0, v 1] := by
    funext i
    fin_cases i <;> simp
  rw [hu]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (koszulCovecCc (I := I) g T).toSection x)
        (unitTensor (I := I) (M := M) x))
      ![tangentLinearMapToModel
          (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v 2),
        v 0, v 1] =
      unitModel (I := I) (M := M) g 3
        (koszulCovecCc (I := I) g T) x
        ![tangentLinearMapToModel
            (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v 2),
          v 0, v 1] from rfl]
  have hkoszul := koszulCc_unitModel_eq_connectionDifference_inner
    (I := I) (M := M) g gm T htie x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
    (metricComparisonEndomorphismField (I := I) (M := M) g gm x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hkoszul
  rw [tangentLinearMapToModel_apply]
  rw [hkoszul]
  rw [gm.symm x
    (PDE.DeTurck.connectionDifference (I := I) gm g x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
    (metricComparisonEndomorphismField (I := I) (M := M) g gm x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)))]
  rw [raised_inner (I := I) (M := M) g gm x, g.symm x]
  change g.inner x (PDE.DeTurck.connectionDifference (I := I) gm g x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) =
    unitModel (I := I) (M := M) g 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) x v
  rw [connLower_unit (I := I) (M := M) g gm x v]
omit sigmaCompactSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceLowOrderOperator_apply
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)
        (covGrad (I := I) (M := M) g 0 2 T) =
      metricLoweredConnectionDifferenceCoefficient (I := I) g gm := by
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, connectionDifferenceLowOrderOperator, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc]
  rw [show operatorFieldApply (I := I) (M := M) g 3 3
      (koszulOperator (I := I) (M := M) g)
      (covGrad (I := I) (M := M) g 0 2 T) =
        koszulCovecCc (I := I) g T by
      rw [← operatorFieldComposition_zero_eq_operatorFieldApply]
      exact koszulOperator_apply_covGrad (I := I) (M := M) g T hT]
  exact connLowerK (I := I) (M := M) g gm T htie

def ricciConnectionDifferenceDerivativeCyclicPermutation : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
def ricciConnectionDifferenceDerivativeFirstPairSwap : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
private def gradRotate : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
omit [NeZero (Module.finrank ℝ E)] in
omit sigmaCompactSpace in
private theorem ricciConnectionDifferenceCovariantDerivativeTensor_reindex
    (g gm : SmoothRiemannianMetric I M) :
    ricciConnectionDifferenceCovariantDerivativeTensor (I := I) (M := M) g gm =
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4
        (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
        (covGrad (I := I) (M := M) g 0 3
          (metricLoweredConnectionDifferenceCoefficient (I := I) g gm)) := by
  rw [operatorFieldComposition_permCoeff_zero]
  let S : SmoothCcTensor g 0 3 := metricLoweredConnectionDifferenceCoefficient (I := I) g gm
  let S' : SmoothCcTensor g 0 3 :=
    domDomCongrSection (I := I) g (finRotate 3) S
  have hrel : ∀ (y : M) (d : Tensor0SSpace 0 I y),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
            S'.toSection y) d) =
        ContinuousMultilinearMap.domDomCongr (finRotate 3)
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
              S.toSection y) d)) := by
    intro y d
    rw [zero_eq_unit (I := I) (M := M) y d, map_smul, map_smul,
      Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          S'.toSection y) (unitTensor (I := I) (M := M) y)) =
      unitModel (I := I) (M := M) g 3 S' y from rfl]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          S.toSection y) (unitTensor (I := I) (M := M) y)) =
      unitModel (I := I) (M := M) g 3 S y from rfl]
    rw [show S' = domDomCongrSection (I := I) g (finRotate 3) S from rfl,
      domDomCongrSection_unitModel]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [smul_apply,
      ContinuousMultilinearMap.domDomCongr_apply,
      ContinuousMultilinearMap.domDomCongr_apply,
      smul_apply]
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [ricciConnectionDifferenceCovariantDerivativeTensor_unitModel (I := I) (M := M) g gm x v]
  rw [domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hda :
      (fun i => v (ricciConnectionDifferenceDerivativeCyclicPermutation i)) = ![v 1, v 2, v 3, v 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hda]
  have hnat := covGrad_rs_toModel_domDomCongr
    (I := I) (M := M) g 0 3 (finRotate 3) S S' hrel x
    (unitTensor (I := I) (M := M) x)
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      ((![v 1, v 0, v 2, v 3] : Fin 4 → E) i))
  have hnat' :
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (covGrad (I := I) (M := M) g 0 3 S').toSection x)
            (unitTensor (I := I) (M := M) x)) ![v 1, v 0, v 2, v 3] =
        ContinuousMultilinearMap.domDomCongr
          (Equiv.Perm.decomposeFin.symm (0, finRotate 3))
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
              (covGrad (I := I) (M := M) g 0 3 S).toSection x)
              (unitTensor (I := I) (M := M) x))) ![v 1, v 0, v 2, v 3] := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hnat
  change unitModel (I := I) (M := M) g 4
      (covGrad (I := I) (M := M) g 0 3 S') x
        ![v 1, v 0, v 2, v 3] =
    unitModel (I := I) (M := M) g 4
      (covGrad (I := I) (M := M) g 0 3 S) x
        ![v 1, v 2, v 3, v 0]
  rw [show S' = domDomCongrSection (I := I) g (finRotate 3) S from rfl]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
        (covGrad (I := I) (M := M) g 0 3
          (domDomCongrSection (I := I) g (finRotate 3) S)).toSection x)
        (unitTensor (I := I) (M := M) x)) _ = _
  rw [hnat']
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have hgrad :
      Equiv.Perm.decomposeFin.symm (0, finRotate 3) = gradRotate := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  rw [hgrad]
  congr 1
  funext i
  fin_cases i <;> rfl
def ricciConnectionDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 4
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
    (covGrad (I := I) (M := M) g 3 3
      (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))
def ricciConnectionPrincipalCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 4 4 4
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
    (slotExtend (I := I) (M := M) g 3 3
      (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))
omit sigmaCompactSpace in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciConnectionDifferenceCovariantDerivativeTensor_split
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    ricciConnectionDifferenceCovariantDerivativeTensor (I := I) (M := M) g gm =
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (ricciConnectionDerivativeCoefficient (I := I) (M := M) g gm)
          (covGrad (I := I) (M := M) g 0 2 T) +
        ccOperatorFieldComp (I := I) (M := M) g 0 4 4
          (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  rw [ricciConnectionDifferenceCovariantDerivativeTensor_reindex (I := I) (M := M) g gm]
  rw [← connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm T hT htie]
  rw [covGrad_operatorFieldComposition_eq, operatorFieldComposition_add_right]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldApplication_assoc]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldApplication_assoc]
  simp only [ricciConnectionDerivativeCoefficient, ricciConnectionPrincipalCoefficient, operatorFieldComposition_zero_eq_operatorFieldApply,
    iteratedCovGrad_succ, iteratedCovGrad_zero]
def ricciConnectionDifferenceDerivativeContractionMonomial
    (g gm : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 2 2
    (decompositionKernelContractionMonomialField (I := I) (M := M) g g G σ)
    (slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm))
def ricciConnectionDifferenceDerivativeContraction
    (g gm : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4) :
    SmoothCcTensor g 2 2 :=
  ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gm G ricciConnectionDifferenceDerivativeCyclicPermutation -
    ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gm G ricciConnectionDifferenceDerivativeFirstPairSwap
def ricciConnectionDifferenceDerivativeMetricWeight
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 2 2
    (slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)) W
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem daWeight_cap
    (g gm : SmoothRiemannianMetric I M)
    (P W : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w)
    {δ η : ℝ} (hδ_lt : δ < 1) (hδ : 0 ≤ δ)
    (hP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ)
    (hη : 0 ≤ η)
    (hW : ∀ (y : M) (v w : TangentSpace I y),
      |ccTensorBilin (I := I) g W y v w| ≤
        η * Real.sqrt (g.inner y v v) *
          Real.sqrt (g.inner y w w))
    (y : M) (v w : TangentSpace I y) :
    |Tensor0SSpace.toModel
        (ccTensorUnitValueSection (I := I) (M := M) g
          (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W) y)
        ![tangentSpaceModelContinuousLinearEquiv (I := I) y v,
          tangentSpaceModelContinuousLinearEquiv (I := I) y w]| ≤
      (η / (1 - δ)) * Real.sqrt (g.inner y v v) *
        Real.sqrt (g.inner y w w) := by
  have hval :
      Tensor0SSpace.toModel
          (ccTensorUnitValueSection (I := I) (M := M) g
            (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W) y)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y v,
            tangentSpaceModelContinuousLinearEquiv (I := I) y w] =
        ccTensorBilin (I := I) g W y
          (metricComparisonEndomorphismField (I := I) (M := M) g gm y v) w := by
    rw [show Tensor0SSpace.toModel
        (ccTensorUnitValueSection (I := I) (M := M) g
          (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W) y) =
      unitModel (I := I) (M := M) g 2
        (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W) y from rfl]
    simp only [ricciConnectionDifferenceDerivativeMetricWeight, unitModel, operatorFieldApplication_toSection,
      ContinuousLinearMap.comp_apply, slotInsertEndoCc_toSection,
      slotInsertEndomorphism_apply_eval]
    have hu :
        Function.update
            ![tangentSpaceModelContinuousLinearEquiv (I := I) y v,
              tangentSpaceModelContinuousLinearEquiv (I := I) y w] 0
            (tangentLinearMapToModel
              (metricComparisonEndomorphismField (I := I) (M := M) g gm y)
              ((![tangentSpaceModelContinuousLinearEquiv (I := I) y v,
                tangentSpaceModelContinuousLinearEquiv (I := I) y w] : Fin 2 → E) 0)) =
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y
              (metricComparisonEndomorphismField (I := I) (M := M) g gm y v),
            tangentSpaceModelContinuousLinearEquiv (I := I) y w] := by
      funext i
      fin_cases i <;> simp [tangentLinearMapToModel_apply]
    rw [hu]
    change unitModel (I := I) (M := M) g 2 W y
        ![tangentSpaceModelContinuousLinearEquiv (I := I) y
            (metricComparisonEndomorphismField (I := I) (M := M) g gm y v),
          tangentSpaceModelContinuousLinearEquiv (I := I) y w] = _
    exact unitModel_eq_ccTensorBilin (I := I) (M := M) g W y
      (metricComparisonEndomorphismField (I := I) (M := M) g gm y v) w
  have hinv := sqrt_inner_metricComparisonEndomorphism_le
    (I := I) (M := M) g gm
    (ccTensorBilinSymm (I := I) g P) htie hδ_lt hδ hP y v
  calc
    _ = |ccTensorBilin (I := I) g W y
          (metricComparisonEndomorphismField (I := I) (M := M) g gm y v) w| := by
      rw [hval]
    _ ≤ η * Real.sqrt (g.inner y
          (metricComparisonEndomorphismField (I := I) (M := M) g gm y v)
          (metricComparisonEndomorphismField (I := I) (M := M) g gm y v)) *
        Real.sqrt (g.inner y w w) := hW _ _ _
    _ ≤ η * ((1 / (1 - δ)) * Real.sqrt (g.inner y v v)) *
        Real.sqrt (g.inner y w w) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv hη) (Real.sqrt_nonneg _)
    _ = (η / (1 - δ)) * Real.sqrt (g.inner y v v) *
        Real.sqrt (g.inner y w w) := by ring
def ricciConnectionDifferenceDerivativeTransposedMonomial
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g 4 2 :=
  curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g
    (ccTensorUnitValueSection (I := I) (M := M) g
      (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W))
    (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
      (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W)) σ
omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem daMono_cap
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : 0 ≤ δ)
    (hTδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hTδ hδZ s) T σ).toSection x) ≤
      (deTurckTermFibreConst (Module.finrank ℝ E) *
        (δ / (1 - δ))) ^ 2 := by
  let gm := metricPerturbationPath (I := I) g T 0 hTδ hδZ s
  obtain ⟨htie, hP⟩ := MetricPathCoefficient.radial_metric g T hδ_lt hTδ hδZ hs
  have hTcap : ∀ (y : M) (v w : TangentSpace I y),
      |ccTensorBilin (I := I) g T y v w| ≤
        δ * Real.sqrt (g.inner y v v) *
          Real.sqrt (g.inner y w w) := by
    intro y v w
    rw [show ccTensorBilin (I := I) g T y v w =
        ccTensorBilinSymm (I := I) g T y v w by
      rw [ccTensorBilinSymm_apply, ← hT y v w]
      ring]
    exact hTδ y v w
  have hratio : 0 ≤ δ / (1 - δ) :=
    div_nonneg hδ (by linarith)
  have hweight := daWeight_cap (I := I) (M := M)
    g gm (s • T) T
    htie hδ_lt hδ hP hδ hTcap
  have hzero_app : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2) y v w = 0 := by
    intro y v w
    have hzero : (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) :=
      (zero_smul ℝ _).symm
    rw [hzero, ccTensorBilinSymm_smul]
    ring
  have htie0 : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w =
        g.inner y v w +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [hzero_app, add_zero]
  have hzero_bound : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) 0 := by
    intro y v w
    rw [hzero_app]
    simp only [abs_zero, zero_mul, le_refl]
  rw [ricciConnectionDifferenceDerivativeTransposedMonomial, curvatureDecompositionMonomialCoeffField_toSection]
  simpa only [gm, sub_zero, one_pow, div_one] using
    (riemannianFiberNormSq_curvatureDecompositionMonomialBiContrFib_le
      (I := I) (M := M) g g (0 : SmoothCcTensor g 0 2)
      htie0 (δ := 0) (by norm_num)
      hzero_bound
      (ccTensorUnitValueSection (I := I) (M := M) g
        (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T))
      hratio hweight σ x)
def ricciConnectionDifferenceDerivativeTransposedCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 4 2 :=
  ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm W ricciConnectionDifferenceDerivativeCyclicPermutation -
    ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm W ricciConnectionDifferenceDerivativeFirstPairSwap
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeTransposedCoefficient_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : 0 ≤ δ)
    (hTδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hTδ hδZ s) T).toSection x) ≤
      (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
        (δ / (1 - δ))) ^ 2 := by
  simp only [ricciConnectionDifferenceDerivativeTransposedCoefficient, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  refine le_trans
    (riemannianFiberNormSq_sub_le (I := I) (M := M)
      g 4 2 x _ _) ?_
  have hA := daMono_cap (I := I) (M := M) g T hT
    hδ_lt hδ hTδ hδZ s hs ricciConnectionDifferenceDerivativeCyclicPermutation x
  have hB := daMono_cap (I := I) (M := M) g T hT
    hδ_lt hδ hTδ hδZ s hs ricciConnectionDifferenceDerivativeFirstPairSwap x
  nlinarith only [hA, hB]
private theorem fullSlot_cap
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ →
        (∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 3 3 x
            ((slotInsertEndoCc (I := I) (M := M) g 2
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤ K := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g (δ₀ := (1 : ℝ) / 3) (by norm_num)
  obtain ⟨K0, hK0, hK0b⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g 3 3
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g g))
  let n : ℝ := Module.finrank ℝ E
  let K := 2 * (n ^ 2 * C 0 + K0)
  refine ⟨K, by
    exact mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (sq_nonneg n) (hC_nn 0)) hK0), ?_⟩
  intro gm P δ hδ_le hδ hP htie x
  have hD0 := hC gm P htie hδ_le hδ hP 0 x
  rw [show (∑ q ∈ Finset.range (0 + 1),
      ∑ e ∈ Finset.Nat.antidiagonalTuple q 0,
        ∏ m : Fin q,
          riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x)) =
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid
        (fun j => riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
          ((iteratedCovGrad (I := I) g 0 2 j P).toSection x)) 0 from rfl,
    DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_zero,
    iteratedCovGrad_zero, mul_one] at hD0
  have hD2 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g 2
    (metricComparisonDifferenceEndomorphismField (I := I) g gm) 0 x
  simp only [iteratedCovGrad_zero, Nat.reduceAdd] at hD2
  have hdiff :
      riemannianFiberNormSq (I := I) (M := M) g 3 3 x
          ((slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonDifferenceEndomorphismField (I := I) g gm)).toSection x) ≤
        n ^ 2 * C 0 := by
    calc
      _ ≤ n ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 1 1 x
          ((slotInsertEndoCc (I := I) (M := M) g 0
            (metricComparisonDifferenceEndomorphismField (I := I) g gm)).toSection x) := by
        simpa only [n] using hD2
      _ ≤ n ^ 2 * C 0 := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Nat.add_zero] using hD0) (sq_nonneg n)
  have hfull :
      metricComparisonEndomorphismField (I := I) (M := M) g gm =
        metricComparisonDifferenceEndomorphismField (I := I) g gm +
          metricComparisonEndomorphismField (I := I) (M := M) g g := by
    apply ContMDiffSection.ext
    intro y
    apply ContinuousLinearMap.ext
    intro v
    change metricComparisonEndomorphism (I := I) g gm y v =
      metricComparisonDifferenceEndomorphism (I := I) g gm y v +
        metricComparisonEndomorphism (I := I) g g y v
    rw [show metricComparisonEndomorphism (I := I) g g y v = v by
      rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]
    exact metricComparisonEndomorphism_eq_diff_add_id (I := I) g gm y v
  rw [hfull, slotInsertEndoCc_add, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  refine le_trans
    (riemannianFiberNormSq_add_le (I := I) (M := M)
      g 3 3 x _ _) ?_
  have hbase := hK0b x
  dsimp only [K]
  nlinarith only [hdiff, hbase]
private theorem dagTop_cap
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2) {δ : ℝ},
        δ ≤ 1 / 3 → 0 ≤ δ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ →
        (∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 4 x
          ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) ≤ K := by
  obtain ⟨KF, hKF, hFb⟩ := fullSlot_cap (I := I) (M := M) g
  obtain ⟨KK, hKK, hKb⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g 3 3 (koszulOperator (I := I) (M := M) g)
  obtain ⟨KP3, hKP3, hP3b⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g 3 3
      (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
  obtain ⟨KP4, hKP4, hP4b⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g 4 4
      (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  let n : ℝ := Module.finrank ℝ E
  let K := KP4 * (n * (KP3 * (KF * KK)))
  refine ⟨K, mul_nonneg hKP4
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hKP3 (mul_nonneg hKF hKK))), ?_⟩
  intro gm P δ hδ_le hδ hP htie x
  have hfull := hFb gm P hδ_le hδ hP htie x
  have hinner := riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 3 3 3 x
    ((slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x)
    ((koszulOperator (I := I) (M := M) g).toSection x)
  rw [← operatorFieldComposition_toSection] at hinner
  have hinner' :
      riemannianFiberNormSq (I := I) (M := M) g 3 3 x
          ((ccOperatorFieldComp (I := I) (M := M) g 3 3 3
            (slotInsertEndoCc (I := I) (M := M) g 2
              (metricComparisonEndomorphismField (I := I) (M := M) g gm))
            (koszulOperator (I := I) (M := M) g)).toSection x) ≤ KF * KK :=
    hinner.trans (mul_le_mul (hfull) (hKb x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 3 3 x _)
      hKF)
  have hconn := riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 3 3 3 x
    ((permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation).toSection x)
    ((ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g gm))
      (koszulOperator (I := I) (M := M) g)).toSection x)
  rw [← operatorFieldComposition_toSection] at hconn
  have hconn' := hconn.trans
    (mul_le_mul (hP3b x) hinner'
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 3 3 x _) hKP3)
  have hslot := riemannianFiberNormSq_slotExtend_eq (I := I) (M := M)
    g 3 3 (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) x
  have hout := riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 4 4 4 x
    ((permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation).toSection x)
    ((slotExtend (I := I) (M := M) g 3 3
      (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)).toSection x)
  rw [← operatorFieldComposition_toSection] at hout
  rw [hslot] at hout
  have hout' :
      riemannianFiberNormSq (I := I) (M := M) g 4 4 x
          ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 4 4 x
            ((permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation).toSection x) *
          ((Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g 3 3 x
              ((connectionDifferenceLowOrderOperator (I := I) (M := M) g gm).toSection x)) := by
    simpa only [ricciConnectionPrincipalCoefficient] using hout
  refine hout'.trans ?_
  dsimp only [K, n]
  exact mul_le_mul (hP4b x)
    (mul_le_mul_of_nonneg_left hconn' (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 3 3 x _)) hKP4

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem mono_trans
    (g : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (decompositionKernelContractionMonomialField
          (I := I) (M := M) g g G σ) W =
      operatorFieldApply (I := I) (M := M) g 4 2
        (curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g
          (ccTensorUnitValueSection (I := I) (M := M) g W)
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g W) σ) G := by
  classical
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [unitModel, unitModel]
  refine congrArg Tensor0SSpace.toModel ?_
  change
    (decompositionKernelContractionMonomialBiContrFib (I := I) (M := M) g
      (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g G) σ x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        W.toSection x) (unitTensor (I := I) (M := M) x)) =
    (curvatureDecompositionMonomialBiContrFib (I := I) (M := M) g
      (ccTensorUnitValueSection (I := I) (M := M) g W) σ x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
        G.toSection x) (unitTensor (I := I) (M := M) x))
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [decompositionKernelContractionMonomialBiContrFib,
    curvatureDecompositionMonomialOrthonormalFrameBiContraction,
    decompositionKernelContractionMonomialFibFixedFrame_toModel,
    curvatureDecompositionMonomialBiContrFib,
    curvatureActionMonomialTrace,
    curvatureDecompositionMonomialFibFixedFrame_toModel]
  rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem daMono_trans
    (g gm : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gm G σ) W =
      operatorFieldApply (I := I) (M := M) g 4 2
        (ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm W σ) G := by
  rw [ricciConnectionDifferenceDerivativeContractionMonomial, ← operatorFieldApplication_assoc]
  exact mono_trans (I := I) (M := M) g G σ
    (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm W)

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit sigmaCompactSpace in
private theorem daContr_trans
    (g gm : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g gm G) W =
      operatorFieldApply (I := I) (M := M) g 4 2
        (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm W) G := by
  rw [ricciConnectionDifferenceDerivativeContraction, ricciConnectionDifferenceDerivativeTransposedCoefficient, operatorFieldApplication_sub_left, operatorFieldApplication_sub_left,
    daMono_trans, daMono_trans]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem daMono_eval
    (g gm : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) (W : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gm G σ) W) x v =
      ∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g 2 W x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (metricComparisonEndomorphismField (I := I) (M := M) g gm x
                    (smoothOrthoFrame (I := I) g x a x)),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g x b x)] *
            unitModel (I := I) (M := M) g 4 G x
              (fun i =>
                (![tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g x a x),
                    tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g x b x),
                    v 0, v 1] : Fin 4 → E) (σ i)) := by
  classical
  rw [ricciConnectionDifferenceDerivativeContractionMonomial, ← operatorFieldApplication_assoc (I := I) (M := M) g 2 2 2]
  rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    decompositionKernelContractionMonomialField_toSection]
  change Tensor0SSpace.toModel
      (curvatureDecompositionMonomialFrameContraction
        (I := I) (M := M)
        (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g G) σ
        (smoothOrthoFrame (I := I) g x) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (operatorFieldApply (I := I) (M := M) g 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)) W).toSection x)
          (unitTensor (I := I) (M := M) x))) v = _
  rw [decompositionKernelContractionMonomialFibFixedFrame_toModel]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · change unitModel (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)) W) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] = _
    rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
      slotInsertEndoCc_toSection, slotInsertEndomorphism_apply_eval]
    have hv :
        Function.update
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x b x)]
            0
            (tangentLinearMapToModel
              (metricComparisonEndomorphismField (I := I) (M := M) g gm x)
              (![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g x a x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g x b x)] 0)) =
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonEndomorphismField (I := I) (M := M) g gm x
                (smoothOrthoFrame (I := I) g x a x)),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] := by
      funext i
      fin_cases i <;> simp [tangentLinearMapToModel_apply]
    rw [hv]
    rfl
  · congr 1
    funext i
    congr 1
    funext j
    fin_cases j <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem unit_sub
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2 (A - B) x v =
      unitModel (I := I) (M := M) g 2 A x v -
        unitModel (I := I) (M := M) g 2 B x v := by
  have hfun : unitModel (I := I) (M := M) g 2 (A - B) x =
      unitModel (I := I) (M := M) g 2 A x -
        unitModel (I := I) (M := M) g 2 B x := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply, Tensor0SSpace.toModel_sub]
  rw [hfun, sub_apply]

omit sigmaCompactSpace in
private theorem ricciCovariantDerivativeConnectionDifference_action
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g W x u v =
        ccTensorBilin (I := I) g W x v u) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciCovariantDerivativeConnectionDifferenceTerm g gm) W =
      operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g gm
          (ricciConnectionDifferenceCovariantDerivativeTensor (I := I) (M := M) g gm)) W := by
  classical
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hexp := ricciCovariantDerivativeConnectionDifference_finiteSum_expansion
    (I := I) (M := M) g gm W hW x
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hexp
  rw [hexp]
  simp only [ricciConnectionDifferenceDerivativeContraction, operatorFieldApplication_sub_left]
  rw [unit_sub (I := I) (M := M) g]
  rw [daMono_eval (I := I) (M := M) g gm _ ricciConnectionDifferenceDerivativeCyclicPermutation W x v,
    daMono_eval (I := I) (M := M) g gm _ ricciConnectionDifferenceDerivativeFirstPairSwap W x v]
  nth_rewrite 1 [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hA :
      (fun i =>
        (![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x p x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x r x), v 0, v 1] :
          Fin 4 → E) (ricciConnectionDifferenceDerivativeCyclicPermutation i)) =
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x r x), v 0, v 1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x p x)] := by
    funext i
    fin_cases i <;> rfl
  have hB :
      (fun i =>
        (![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x p x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x r x), v 0, v 1] :
          Fin 4 → E) (ricciConnectionDifferenceDerivativeFirstPairSwap i)) =
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x r x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x p x), v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hA, hB]
  ring

def ricciCovariantDerivativeConnectionDifferenceLowOrder
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g gm
    (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (ricciConnectionDerivativeCoefficient (I := I) (M := M) g gm)
      (covGrad (I := I) (M := M) g 0 2 T))

def ricciConnectionDifferenceTopOrderCoefficient
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 4 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 4 4 2
    (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)
    (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)

omit sigmaCompactSpace in
private theorem ricciCovariantDerivativeConnectionDifference_decomposition
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (hW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g W x u v =
        ccTensorBilin (I := I) g W x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciCovariantDerivativeConnectionDifferenceTerm g gm) W =
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gm P) W +
        operatorFieldApply (I := I) (M := M) g 4 2
          (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm W)
          (iteratedCovGrad (I := I) g 0 2 2 P) := by
  rw [ricciCovariantDerivativeConnectionDifference_action (I := I) (M := M) g gm W hW]
  rw [daContr_trans]
  rw [ricciConnectionDifferenceCovariantDerivativeTensor_split (I := I) (M := M) g gm P hP htie]
  rw [operatorFieldApplication_add_right]
  rw [← daContr_trans]
  simp only [ricciCovariantDerivativeConnectionDifferenceLowOrder, ricciConnectionDifferenceTopOrderCoefficient]
  simp only [operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [← operatorFieldApplication_assoc]

def ricciConnectionDifferenceLowOrderCoefficient
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ricciConnectionDifferenceQuadraticTerm g gm +
    ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gm T

private theorem ricciTop_cap
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        ∀ (hTδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hTδ hδZ s) T).toSection x) ≤
          (K * (δ / (1 - δ))) ^ 2 := by
  obtain ⟨KD, hKD, hDb⟩ := dagTop_cap (I := I) (M := M) g
  let K := 2 * deTurckTermFibreConst (Module.finrank ℝ E) * (1 + KD)
  refine ⟨K, mul_nonneg
    (mul_nonneg (by norm_num)
      (by
        exact Real.sqrt_nonneg _ :
          0 ≤ deTurckTermFibreConst (Module.finrank ℝ E)))
    (by linarith), ?_⟩
  intro T hT δ hδ_le hδ hTδ hδZ s hs x
  let gm := metricPerturbationPath (I := I) g T 0 hTδ hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  obtain ⟨htie, hP⟩ := MetricPathCoefficient.radial_metric g T hδ_lt hTδ hδZ hs
  have hA := ricciConnectionDifferenceDerivativeTransposedCoefficient_fiberNormSq_le (I := I) (M := M) g T hT
    hδ_lt hδ hTδ hδZ s hs x
  have hD := hDb gm P hδ_le hδ hP htie x
  have hc := riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 4 4 2 x
    ((ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection x)
    ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x)
  rw [← operatorFieldComposition_toSection] at hc
  have hprod := mul_le_mul hA hD
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 4 x _)
    (sq_nonneg (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
      (δ / (1 - δ))))
  calc
    _ ≤ riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection x) *
      riemannianFiberNormSq (I := I) (M := M) g 4 4 x
        ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) := by
      simpa only [ricciConnectionDifferenceTopOrderCoefficient, gm] using hc
    _ ≤ (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
          (δ / (1 - δ))) ^ 2 * KD := hprod
    _ ≤ (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
          (δ / (1 - δ))) ^ 2 * (1 + KD) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [hKD]
    _ = (K * (δ / (1 - δ))) ^ 2 := by
      simp only [K]
      ring

def ricciConnectionDifferenceSecondDerivativeContraction
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g gm
    (ccOperatorFieldComp (I := I) (M := M) g 0 4 4
      (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)
      (iteratedCovGrad (I := I) g 0 2 2 P))

def reducedRicciConnectionDifferenceLowOrderCoefficient
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ccInputSlotSymm (I := I) (M := M) g
    (linearizedRicciConnectionDifferenceOrder0CoeffField
        (I := I) (M := M) g gm -
      ricciConnectionDifferenceSecondDerivativeContraction (I := I) (M := M) g gm P)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ccInputSlotSymm_apply_of_symmetric
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (W : SmoothCcTensor g 0 2)
    (hW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g W x u v =
        ccTensorBilin (I := I) g W x v u) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSymm (I := I) (M := M) g C) W =
      operatorFieldApply (I := I) (M := M) g 2 2 C W := by
  have hswap :
      operatorFieldApply (I := I) (M := M) g 2 2
          (ccInputSlotSwapField (I := I) (M := M) g) W = W := by
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
      ccSlotSwapField_toSection]
    change Tensor0SSpace.toModel
        (slotSwapFib (I := I) (M := M) x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            W.toSection x) (unitTensor (I := I) (M := M) x))) v =
      unitModel (I := I) (M := M) g 2 W x v
    rw [slotSwapFib_apply,
      Tensor0SSpace.toModel_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    have hv :
        (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext i
      fin_cases i <;> rfl
    have hv' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    conv_rhs => rw [hv']
    have hunit :
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              W.toSection x) (unitTensor (I := I) (M := M) x)) =
          unitModel (I := I) (M := M) g 2 W x := rfl
    rw [hunit]
    have hleft := unitModel_eq_ccTensorBilin (I := I) (M := M) g W x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    have hright := unitModel_eq_ccTensorBilin (I := I) (M := M) g W x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
    change unitModel (I := I) (M := M) g 2 W x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))] = _ at hleft
    change unitModel (I := I) (M := M) g 2 W x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))] = _ at hright
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hleft hright
    rw [hleft, hright]
    exact hW x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
  unfold ccInputSlotSymm
  rw [operatorFieldApplication_smul_left, operatorFieldApplication_add_left, ← operatorFieldApplication_assoc, hswap]
  module

omit sigmaCompactSpace in
private theorem ricciConnectionDifference_decomposition
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (hW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g W x u v =
        ccTensorBilin (I := I) g W x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g gm) W =
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W +
        operatorFieldApply (I := I) (M := M) g 4 2
          (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm W)
          (iteratedCovGrad (I := I) g 0 2 2 P) := by
  rw [ricciCoeff_split, operatorFieldApplication_add_left]
  rw [ricciCovariantDerivativeConnectionDifference_decomposition (I := I) (M := M) g gm P W hP hW htie]
  simp only [ricciConnectionDifferenceLowOrderCoefficient, ricciConnectionDifferenceTopOrderCoefficient, operatorFieldApplication_add_left]
  module

omit sigmaCompactSpace in
private theorem safeLow_action
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (hW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g W x u v =
        ccTensorBilin (I := I) g W x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W =
      operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W := by
  rw [reducedRicciConnectionDifferenceLowOrderCoefficient, ccInputSlotSymm_apply_of_symmetric (I := I) (M := M) g _ W hW,
    operatorFieldApplication_sub_left]
  have hconn := ricciConnectionDifference_decomposition (I := I) (M := M)
    g gm P W hP hW htie
  have htop :
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceSecondDerivativeContraction (I := I) (M := M) g gm P) W =
        operatorFieldApply (I := I) (M := M) g 4 2
          (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm W)
          (iteratedCovGrad (I := I) g 0 2 2 P) := by
    rw [ricciConnectionDifferenceSecondDerivativeContraction, daContr_trans, operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldApplication_assoc]
    rfl
  rw [htop, hconn]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem ccSwap_app
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSwapField (I := I) (M := M) g) W =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) W := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [domDomCongrSection_unitModel]
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ccSlotSwapField_toSection]
  change Tensor0SSpace.toModel
      (slotSwapFib (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x))) v =
    (ContinuousMultilinearMap.domDomCongr
      (Equiv.swap (0 : Fin 2) 1)
      (unitModel (I := I) (M := M) g 2 W x)) v
  rw [slotSwapFib_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem ccInputSlotSymm_action
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSymm (I := I) (M := M) g C) W =
      operatorFieldApply (I := I) (M := M) g 2 2 C
        (ccTensor02Symm (I := I) (M := M) g W) := by
  unfold ccInputSlotSymm
  rw [operatorFieldApplication_smul_left, operatorFieldApplication_add_left, ← operatorFieldApplication_assoc,
    ccSwap_app (I := I) (M := M) g W]
  unfold ccTensor02Symm
  rw [operatorFieldApplication_smul_right, operatorFieldApplication_add_right]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem cc22_ext
    (g : SmoothRiemannianMetric I M) (C D : SmoothCcTensor g 2 2)
    (h : ∀ W : SmoothCcTensor g 0 2,
      operatorFieldApply (I := I) (M := M) g 2 2 C W =
        operatorFieldApply (I := I) (M := M) g 2 2 D W) :
    C = D := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext fun x => ?_
  refine tensorRSSpace_ext 2 2 x fun u => ?_
  let V : TensorRSSpace 0 2 I x :=
    (show TensorRSSpace 0 2 I x from
      ((MixedSection.eval₀ (F := E)
        (E := (TangentSpace I : M → Type _)) x).smulRight u))
  obtain ⟨σW, hσW⟩ := ContMDiffSection.exists_eq_at
    (I := I) (n := (⊤ : ℕ∞)) (F := TensorRSModel 0 2 ℝ E)
    (V := fun z : M => TensorRSSpace 0 2 I z) x V
  let W₀ : SmoothCcTensor g 0 2 :=
    { toSection := σW
      hasCompactSupport := HasCompactSupport.of_compactSpace _ }
  have h1 : (operatorFieldApply (I := I) (M := M) g 2 2 C W₀).toSection x =
      (operatorFieldApply (I := I) (M := M) g 2 2 D W₀).toSection x := by
    rw [h W₀]
  have h2 : (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        C.toSection x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        W₀.toSection x) (unitTensor (I := I) (M := M) x)) =
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        D.toSection x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        W₀.toSection x) (unitTensor (I := I) (M := M) x)) := by
    exact congrArg
      (fun Z : TensorRSSpace 0 2 I x =>
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from Z)
          (unitTensor (I := I) (M := M) x)) h1
  have hWval :
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        W₀.toSection x) (unitTensor (I := I) (M := M) x) = u := by
    rw [show W₀.toSection x = V from hσW]
    change ((MixedSection.eval₀ (F := E)
        (E := (TangentSpace I : M → Type _)) x).smulRight u)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) 1) = u
    rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
      ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rwa [hWval] at h2

def symmetrizedRicciConnectionDifferenceLowOrderCoefficient
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ccInputSlotSymm (I := I) (M := M) g
    (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P)

omit sigmaCompactSpace in
private theorem ricciGood_eq_safe
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P =
      reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P := by
  apply cc22_ext (I := I) (M := M) g
  intro W
  rw [symmetrizedRicciConnectionDifferenceLowOrderCoefficient, ccInputSlotSymm_action]
  rw [reducedRicciConnectionDifferenceLowOrderCoefficient, ccInputSlotSymm_action]
  let SW := ccTensor02Symm (I := I) (M := M) g W
  have hSW : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g SW x u v =
        ccTensorBilin (I := I) g SW x v u := by
    intro x u v
    simp only [SW, smoothCcTensorBilinForm_ccTensor02Symm, ccTensorBilinSymm_apply]
    ring
  have hs := safeLow_action (I := I) (M := M)
    g gm P SW hP hSW htie
  rw [reducedRicciConnectionDifferenceLowOrderCoefficient,
    ccInputSlotSymm_apply_of_symmetric (I := I) (M := M) g _ SW hSW] at hs
  exact hs.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem joint_eval0
    (g : SmoothRiemannianMetric I M) {s : ℕ} {S : Set ℝ}
    (A : ℝ → SmoothCcTensor g 0 s)
    (hA : JointlySmoothCcTensorFamily (I := I) g 0 s S A) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun x : M => Tensor0SSpace s I x) p.1
        ((A p.2).toSection p.1
          (unitZeroSec (I := I) (M := M) p.1)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hu : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) p.1
        (unitZeroSec (I := I) (M := M) p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (unitZeroSec (I := I) (M := M)).contMDiff.comp_contMDiffOn
      contMDiffOn_fst
  exact ContMDiffOn.clm_bundle_apply (b := Prod.fst) hA hu

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem term_const
    (g : SmoothRiemannianMetric I M) {r : ℕ}
    (A : SmoothCcTensor g r 2) {δ δ' : ℝ} :
    JointlySmoothCcTensorFamily g r 2 (metricPerturbationPathDomain δ δ') (fun _ => A) := by
  exact JointlySmoothCcTensorFamily.const (I := I) (M := M)
    (S := metricPerturbationPathDomain δ δ') g A

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem term_comp
    (g : SmoothRiemannianMetric I M) (a b : ℕ)
    (A : ℝ → SmoothCcTensor g b 2) (B : SmoothCcTensor g a b)
    {δ δ' : ℝ}
    (hA : JointlySmoothCcTensorFamily g b 2 (metricPerturbationPathDomain δ δ') A) :
    JointlySmoothCcTensorFamily g a 2 (metricPerturbationPathDomain δ δ')
      (fun t => ccOperatorFieldComp (I := I) (M := M) g a b 2 (A t) B) := by
  have hA' : JointlySmoothCcTensorFamily (I := I) g b 2
      (metricPerturbationPathDomain δ δ') A := hA
  have hB := JointlySmoothCcTensorFamily.const (I := I) (M := M)
    (S := metricPerturbationPathDomain δ δ') g B
  exact JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := a) (b := b) (c := 2) g hA' hB

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifferenceLowOrderOperator_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 3
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceLowOrderOperator (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have hi := JointlySmoothCcTensorFamily.slotInsertComparison (I := I) (M := M) g 2 T hδ hδZ
  have hk := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ)
    g (koszulOperator (I := I) (M := M) g)
  have hinner := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hi hk
  have hp := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ)
    g (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hp hinner
  simpa only [connectionDifferenceLowOrderOperator] using hout

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem dagTop_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 4 4
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionPrincipalCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have hc := connectionDifferenceLowOrderOperator_joint (I := I) (M := M) g T hδ hδZ
  have hs := JointlySmoothCcTensorFamily.extendSlot (I := I) (M := M) g _ hc
  have hp := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ)
    g (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hp hs
  simpa only [ricciConnectionPrincipalCoefficient] using hout

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem daMono_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (G : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) G σ) := by
  have hk := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ)
    g (decompositionKernelContractionMonomialField
      (I := I) (M := M) g g G σ)
  have hi := JointlySmoothCcTensorFamily.slotInsertComparison (I := I) (M := M) g 1 T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hk hi
  simpa only [JointlySmoothCcTensorFamily, ricciConnectionDifferenceDerivativeContractionMonomial] using hout

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem daContr_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (G : SmoothCcTensor g 0 4) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) G) := by
  have hA := daMono_joint (I := I) (M := M)
    g T hδ hδZ G ricciConnectionDifferenceDerivativeCyclicPermutation
  have hB := daMono_joint (I := I) (M := M)
    g T hδ hδZ G ricciConnectionDifferenceDerivativeFirstPairSwap
  simpa only [ricciConnectionDifferenceDerivativeContraction] using
    JointlySmoothCcTensorFamily.sub g hA hB

omit [BoundarylessManifold I M] in
omit sigmaCompactSpace in
private theorem daTrans_joint
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  rw [JointlySmoothCcTensorFamily]
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 4 ℝ E)
    (V₁ := fun x : M => Tensor0SSpace 4 I x)
    (F₂ := Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) W).toSection p.1)
    (S := metricPerturbationPathDomain δ δ)
  intro G
  let Gc : SmoothCcTensor g 0 4 :=
    smoothCcTensorOfCovariantSection (I := I) (M := M) g G
  have hc := daContr_joint (I := I) (M := M)
    g T hδ hδZ Gc
  have hc' : JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeContraction (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) Gc) := hc
  have hW := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ) g W
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 0) (b := 2) (c := 2) g hc' hW
  have heval := joint_eval0 (I := I) (M := M) g _ hout
  refine heval.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun x : M => Tensor0SSpace 2 I x) p.1 z) ?_
  have h := congrArg (fun Z : SmoothCcTensor g 0 2 => Z.toSection p.1)
    (daContr_trans (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2)
      Gc W)
  have hunit := congrArg
    (fun L : Tensor0SSpace 0 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 =>
      L (unitZeroSec (I := I) (M := M) p.1)) h
  simp only [operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply] at hunit
  rw [show Gc.toSection p.1
      (unitZeroSec (I := I) (M := M) p.1) = G p.1 by
    exact smoothCcTensorOfCovariantSection_apply_unitTensor (I := I) (M := M) g G p.1] at hunit
  simpa only [operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply] using hunit.symm

omit [BoundarylessManifold I M] in
omit sigmaCompactSpace in
private theorem ricciTop_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := by
  have hA := daTrans_joint (I := I) (M := M)
    g T T hδ hδZ
  have hB := dagTop_joint (I := I) (M := M)
    g T hδ hδZ
  have hA' : JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := hA
  rw [JointlySmoothCcTensorFamily]
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 4) (b := 4) (c := 2) g hA' hB
  simpa only [ricciConnectionDifferenceTopOrderCoefficient] using hout

omit sigmaCompactSpace in
omit [BoundarylessManifold I M] in
private theorem danger_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceSecondDerivativeContraction (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) (t • T)) := by
  rw [JointlySmoothCcTensorFamily]
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E)
    (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (ricciConnectionDifferenceSecondDerivativeContraction (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2)
        (p.2 • T)).toSection p.1)
    (S := metricPerturbationPathDomain δ δ)
  intro W
  let Wc : SmoothCcTensor g 0 2 :=
    smoothCcTensorOfCovariantSection (I := I) (M := M) g W
  have hTop := daTrans_joint (I := I) (M := M)
    g T Wc hδ hδZ
  have hTop' : JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) Wc) := hTop
  have hDag := dagTop_joint (I := I) (M := M)
    g T hδ hδZ
  have hD2 := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
    metricPerturbationPathDomain δ δ) g
    (iteratedCovGrad (I := I) g 0 2 2 T)
  have hsD2 := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hD2
  have hG := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hDag hsD2
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 0) (b := 4) (c := 2) g hTop' hG
  have heval := joint_eval0 (I := I) (M := M) g _ hout
  refine heval.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun x : M => Tensor0SSpace 2 I x) p.1 z) ?_
  have h := congrArg (fun Z : SmoothCcTensor g 0 2 => Z.toSection p.1)
    (daContr_trans (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2)
      (ccOperatorFieldComp (I := I) (M := M) g 0 4 4
        (ricciConnectionPrincipalCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2))
        (iteratedCovGrad (I := I) g 0 2 2 (p.2 • T)))
      Wc)
  have hunit := congrArg
    (fun L : Tensor0SSpace 0 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 =>
      L (unitZeroSec (I := I) (M := M) p.1)) h
  simp only [operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply] at hunit
  rw [show Wc.toSection p.1
      (unitZeroSec (I := I) (M := M) p.1) = W p.1 by
    exact smoothCcTensorOfCovariantSection_apply_unitTensor (I := I) (M := M) g W p.1] at hunit
  simpa only [ricciConnectionDifferenceSecondDerivativeContraction, iteratedCovGrad_smul,
    operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply] using hunit

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem inputSymm_joint
    (g : SmoothRiemannianMetric I M) {δ : ℝ}
    (C : ℝ → SmoothCcTensor g 2 2)
    (hC : JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ) C) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ccInputSlotSymm (I := I) (M := M) g (C t)) := by
  have hswap := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hC
    (JointlySmoothCcTensorFamily.const (I := I) (M := M) (S :=
      metricPerturbationPathDomain δ δ) g
      (ccSlotSwapField (I := I) (M := M) g))
  change JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
    (fun t => ccOperatorFieldComp (I := I) (M := M) g 2 2 2
      (C t) (ccSlotSwapField (I := I) (M := M) g)) at hswap
  have hadd := JointlySmoothCcTensorFamily.add g hC hswap
  simpa only [ccInputSlotSymm] using
    JointlySmoothCcTensorFamily.smul g (1 / 2 : ℝ) hadd

omit sigmaCompactSpace in
private theorem safeLow_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) (t • T)) := by
  have hraw :=
    linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
      (I := I) (M := M) g T 0 hδ hδZ
  have hdanger := danger_joint (I := I) (M := M)
    g T hδ hδZ
  have hsub := JointlySmoothCcTensorFamily.sub g hraw hdanger
  have hsymm := inputSymm_joint (I := I) (M := M) g _ hsub
  change JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
    (fun t => ccInputSlotSymm (I := I) (M := M) g
        (linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ t) -
          ricciConnectionDifferenceSecondDerivativeContraction
            (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ t) (t • T))) at hsymm
  exact hsymm

omit sigmaCompactSpace in
private theorem half_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciPalatiniHalfCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have hconn :=
    linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
      (I := I) (M := M) g T 0 hδ hδZ
  have hriem : JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
    (fun t => ricciOrderZeroRiemannCoeff
        (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
    rw [JointlySmoothCcTensorFamily]
    exact ricciOrderZeroRiemannCoeff_metricPerturbationPath_jointContMDiff
      (I := I) (M := M) g T 0 hδ hδZ
  have hsum := JointlySmoothCcTensorFamily.add g
    hconn (JointlySmoothCcTensorFamily.smul g (1 / 2 : ℝ) hriem)
  simpa only [ricciPalatiniHalfCoefficient,
    linearizedRicciConnectionDifferenceOrder0Coeff] using hsum

omit sigmaCompactSpace in
private theorem low_order_decomposition_joint_continuous
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciDecomposition0 (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) (t • T)) := by
  have hriem := term_const (I := I) (M := M) g
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g g)
    (δ := δ) (δ' := δ)
  have hAA :=
    ricciOrderZeroAACommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hδ hδZ
  have hBackground :=
    ricciOrderZeroBackgroundRCommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hδ hδZ
  have hBackground0 := term_const (I := I) (M := M) g
    (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g)
    (δ := δ) (δ' := δ)
  have hBackgroundDiff := JointlySmoothCcTensorFamily.sub g hBackground hBackground0
  have hSwap := term_comp (I := I) (M := M) g 2 2 _
    (ccSlotSwapField (I := I) (M := M) g) hBackgroundDiff
  have hSharp :=
    ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hδ hδZ
  have hFold :=
    ricciContractionRemainderField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hδ hδZ
  have htail := JointlySmoothCcTensorFamily.sub g
    (JointlySmoothCcTensorFamily.add g hSwap
      (JointlySmoothCcTensorFamily.smul g (1 / 2 : ℝ) hSharp))
    hFold
  have hinner := JointlySmoothCcTensorFamily.add g hAA htail
  have hall := JointlySmoothCcTensorFamily.add g hriem
    (JointlySmoothCcTensorFamily.smul g (2 : ℝ) hinner)
  simpa only [ricciDecomposition0] using hall

def pathIntegrand
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (-2 : ℝ) • reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
    deTurckLieCoeffField (I := I) (M := M) g gm g_bg +
    lieCorrectionZeroField (I := I) (M := M) g gm g_bg -
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
      lieDecompositionQ lieDecompositionEps s

omit sigmaCompactSpace in
theorem selfLow_good
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      (-2 : ℝ) • symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
        deTurckLieCoeffField (I := I) (M := M) g gm g_bg +
        lieCorrectionZeroField (I := I) (M := M) g gm g_bg -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps s := by
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  obtain ⟨hP, htie, _⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hgood := ricciGood_eq_safe (I := I) (M := M) g gm P hP htie
  simp only [pathIntegrand]
  rw [← hgood]

def ricciDeTurckSelfTopOrderCoefficient
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 4 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (-2 * s : ℝ) • ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T +
    (-1 : ℝ) • ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem topKernel_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
    rhsDecompositionTop (I := I) (M := M) g T hδ hδZ s +
          ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ s -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g =
      lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
        (-2 * s : ℝ) • ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T := by
  simp only [rhsDecompositionTop, rhsDecomposition2, ricciDeTurckSelfTopOrderCoefficient]
  module

omit sigmaCompactSpace in
omit [I.Boundaryless] in
theorem lieCorrectionZero_decomposition
    (g gm g_bg : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 2 2) :
    deTurckLieCoeffField (I := I) (M := M) g gm g_bg +
          lieCorrectionZeroField (I := I) (M := M) g gm g_bg - Q =
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g_bg - Q) +
        (deTurckLieEndoTermField (I := I) (M := M) g gm g_bg -
          deTurckLieEndoTermField (I := I) (M := M) g gm g) +
        ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
              lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
            lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g_bg) +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm) := by
  rw [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm]
  rw [← tail_base_split (I := I) (M := M) g gm g_bg]
  abel

omit sigmaCompactSpace in
private theorem selfLow_decomp
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      (-2 : ℝ) • reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
        ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g_bg -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g_bg -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g_bg) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm)) := by
  simp only [pathIntegrand]
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Q := deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
    lieDecompositionQ lieDecompositionEps s
  have hlie := lieCorrectionZero_decomposition (I := I) (M := M) g gm g_bg Q
  have hreassoc (A B C D : SmoothCcTensor g 2 2) :
      A + B + C - D = A + (B + C - D) := by
    module
  rw [hreassoc
    ((-2 : ℝ) • reducedRicciConnectionDifferenceLowOrderCoefficient
      (I := I) (M := M) g gm (s • T))
    (deTurckLieCoeffField (I := I) (M := M) g gm g_bg)
    (lieCorrectionZeroField (I := I) (M := M) g gm g_bg) Q, hlie]

private def oldRicci
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (-2 : ℝ) • ricciPalatiniHalfCoefficient (I := I) (M := M) g gm +
    ricciDecomposition0 (I := I) (M := M) g gm (s • T)

omit [SigmaCompactSpace M] in
private theorem selfLow_eq
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ s =
      (-2 : ℝ) • reducedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) (s • T) +
        (rhsDecomposition0 (I := I) (M := M) g g_bg T hδ hδZ s -
          oldRicci (I := I) (M := M) g T hδ hδZ s) := by
  simp only [pathIntegrand, oldRicci, rhsDecomposition0, lieDecomposition0]
  rw [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm]
  module

omit sigmaCompactSpace in
private theorem oldRicci_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (oldRicci (I := I) (M := M) g T hδ hδZ) := by
  have hh := half_joint (I := I) (M := M) g T hδ hδZ
  have hscaled := JointlySmoothCcTensorFamily.smul g (-2 : ℝ) hh
  have hdecomposition := low_order_decomposition_joint_continuous (I := I) (M := M)
    g T hδ hδZ
  have hsum := JointlySmoothCcTensorFamily.add g hscaled hdecomposition
  change JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
    (fun s => (-2 : ℝ) • ricciPalatiniHalfCoefficient
          (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) +
        ricciDecomposition0 (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) (s • T))
  exact hsum

omit sigmaCompactSpace in
theorem selfLow_joint
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
      (pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ) := by
  have hsafe := safeLow_joint (I := I) (M := M)
    g T hδ hδZ
  have hsafe' := JointlySmoothCcTensorFamily.smul g (-2 : ℝ) hsafe
  have hfull := rhsDecomposition0_joint (I := I) (M := M)
    g g_bg T hδ hδZ
  have hold := oldRicci_joint (I := I) (M := M)
    g T hδ hδZ
  have htail := JointlySmoothCcTensorFamily.sub g hfull hold
  have hall := JointlySmoothCcTensorFamily.add g hsafe' htail
  convert hall using 1
  funext s
  exact selfLow_eq (I := I) (M := M)
    g g_bg T hδ hδZ s

omit [BoundarylessManifold I M] in
omit sigmaCompactSpace in
theorem selfTop_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
      (ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ) := by
  have htop := ricciTop_joint (I := I) (M := M)
    g T hδ hδZ
  have htop' : JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun s => ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ s) T) := htop
  have hparam := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M)
    g htop'
  change JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
    (fun s => s • ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ s) T) at hparam
  have htopScaled := JointlySmoothCcTensorFamily.smul g (-2 : ℝ) hparam
  have hpal :=
    riemannPalatiniDecompositionC2Family_covariantJetJointSmoothness
      (I := I) (M := M) g T hδ hδZ ricciDecompositionQA ricciDecompositionQB
  have hdecomposition := JointlySmoothCcTensorFamily.smul g (2 : ℝ) hpal
  have hdecomposition' : JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
    (fun s => ricciDecomposition2 (I := I) (M := M)
        g T hδ hδZ s) := by
    simpa only [ricciDecomposition2] using hdecomposition
  have hneg := JointlySmoothCcTensorFamily.smul g (-1 : ℝ) hdecomposition'
  have hall := JointlySmoothCcTensorFamily.add g htopScaled hneg
  change JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
    (fun s => (-2 * s : ℝ) •
          ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ s) T +
        (-1 : ℝ) • ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s)
  simpa only [smul_smul] using hall

omit sigmaCompactSpace in
theorem self_remainder_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (rhsDecomposition0 (I := I) (M := M) g g_bg T hδ hδZ s) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ s) T +
        operatorFieldApply (I := I) (M := M) g 4 2
          (ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ s)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  obtain ⟨hP, htie, _⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hconn := ricciConnectionDifference_decomposition (I := I) (M := M)
    g gm P T hP hT htie
  have hsafe := safeLow_action (I := I) (M := M)
    g gm P T hP hT htie
  have hkernel :=
    operatorFieldApplication_decompositionKernelContractionField (I := I) (M := M) g gm
      (iteratedCovGrad (I := I) g 0 2 2 P)
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 T
  have hsymm : ccTensor02Symm (I := I) (M := M) g T = T :=
    ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  have hpal :
      ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s =
        (2 * s : ℝ) •
          curvatureDecompositionKernelCoeffField (I := I) (M := M) g gm
            (ccTensorUnitValueSection (I := I) (M := M) g T)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g T)
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 *
              Equiv.swap (1 : Fin 4) 3) 1 := by
    rw [ricciDecomposition2,
      riemannPalatiniDecompositionC2Family_eq_ccTensor02Symm_kernel
        (I := I) (M := M) g T hδ hδZ
        ricciDecompositionQA ricciDecompositionQB (fun _ => rfl) s,
      hsymm, smul_smul]
    rfl
  rw [rhsDecomposition_eq (I := I) (M := M) g g_bg T
    hδ hδZ hT hδ_lt s hs]
  simp only [operatorFieldApplication_add_left, operatorFieldApplication_sub_left, operatorFieldApplication_smul_left]
  rw [hconn, ← hsafe, hkernel]
  simp only [P, iteratedCovGrad_smul, operatorFieldApplication_smul_right]
  have hLie :
      operatorFieldApply (I := I) (M := M) g 2 2
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg) T +
        operatorFieldApply (I := I) (M := M) g 2 2
          (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg) T =
      operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieCoeffField (I := I) (M := M) g gm g_bg) T := by
    rw [← operatorFieldApplication_add_left]
    rw [deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gm g_bg]
  simp only [pathIntegrand, ricciDeTurckSelfTopOrderCoefficient, gm,
    operatorFieldApplication_add_left, operatorFieldApplication_sub_left,
    operatorFieldApplication_smul_left]
  rw [hpal]
  simp only [operatorFieldApplication_smul_left]
  rw [← sub_eq_zero]
  calc
    _ =
        (operatorFieldApply (I := I) (M := M) g 2 2
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg) T +
          operatorFieldApply (I := I) (M := M) g 2 2
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg) T) -
        operatorFieldApply (I := I) (M := M) g 2 2
          (deTurckLieCoeffField (I := I) (M := M) g gm g_bg) T := by
      module
    _ = 0 := by rw [hLie, sub_self]

def selfLowInt
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (selfLow_joint (I := I) (M := M) g g_bg T hδ hδZ)
def selfTopInt
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 4 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 4 2
    (ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (selfTop_joint (I := I) (M := M) g T hδ hδZ)
omit sigmaCompactSpace in
private theorem zero_order_decomposition_self
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (rhsDecomposition0Int (I := I) (M := M) g g_bg T
          hδ_lt hδ hδZ) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (selfLowInt (I := I) (M := M) g g_bg T
            hδ_lt hδ hδZ) T +
        operatorFieldApply (I := I) (M := M) g 4 2
          (selfTopInt (I := I) (M := M) g T
            hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  classical
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  exact pathIntegralCoeffField_apply_eq_add g T T (iteratedCovGrad g 0 2 2 T)
    metricPerturbationPathDomain_isOpen hSI
    (rhsDecomposition0_joint g g_bg T hδ hδZ)
    (selfLow_joint g g_bg T hδ hδZ) (selfTop_joint g T hδ hδZ)
    (fun _ hs => self_remainder_decomposition g g_bg T hT hδ_lt hδ hδZ hs)

private theorem secondOrderCoefficient_fibre_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ → ∀ (hδ_lt : δ < 1)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((rhsDecompositionTopInt (I := I) (M := M) g T hδ_lt hδ hδZ +
              selfTopInt (I := I) (M := M) g T hδ_lt hδ hδZ -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
          (K * (δ / (1 - δ) ^ 2)) ^ 2 := by
  obtain ⟨KP, hKP, hPb⟩ := metricPrincipalDefect_cap (I := I) (M := M) g
  obtain ⟨KR, hKR, hRb⟩ := ricciTop_cap (I := I) (M := M) g
  let KL := 4 * deTurckTermFibreConst (Module.finrank ℝ E)
  let K0 := 4 * KL ^ 2 + 4 * KP ^ 2 + 8 * KR ^ 2
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨Real.sqrt K0, Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ_lt hδ hδZ x
  let Φ := rhsDecompositionTop (I := I) (M := M) g T hδ hδZ
  let Ψ := ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ
  let C := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hΦ := rhsDecompositionTop_joint (I := I) (M := M)
    g T hδ_lt hδ hδZ
  have hΨ := selfTop_joint (I := I) (M := M) g T hδ hδZ
  have hC := term_const (I := I) (M := M) g (δ := δ) (δ' := δ) C
  have hKern := JointlySmoothCcTensorFamily.sub g
    (JointlySmoothCcTensorFamily.add g hΦ hΨ) hC
  let r1 := δ / (1 - δ)
  let r2 := δ / (1 - δ) ^ 2
  have hr1 : 0 ≤ r1 := div_nonneg hδ0 (by linarith)
  have hr2 : 0 ≤ r2 := div_nonneg hδ0 (sq_nonneg _)
  have hr12 : r1 ≤ r2 := by
    have hb : 0 < 1 - δ := by linarith
    rw [div_le_div_iff₀ hb (sq_pos_of_pos hb)]
    nlinarith only [mul_nonneg (sq_nonneg δ) (le_of_lt hb)]
  apply path_add_sub_cap (I := I) (M := M) g 4 hSI Φ Ψ C
    hΦ hΨ hKern x (Real.sqrt K0 * r2)
    (mul_nonneg (Real.sqrt_nonneg _) hr2)
  intro s hs
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  obtain ⟨htie, hP⟩ := MetricPathCoefficient.radial_metric g T hδ_lt hδ hδZ hs
  have hL := lieDecomposition2_cap (I := I) (M := M)
    g T hδ_lt hδ0 hδ hδZ hs x
  have hP1 := hPb gm P hδ_lt hδ0 htie hP x
  have hR1 := hRb T hT hδ_le hδ0 hδ hδZ s hs x
  have hP2 := hP1.trans (pow_le_pow_left₀
    (mul_nonneg hKP hr1) (mul_le_mul_of_nonneg_left hr12 hKP) 2)
  have hR2 := hR1.trans (pow_le_pow_left₀
    (mul_nonneg hKR hr1) (mul_le_mul_of_nonneg_left hr12 hKR) 2)
  have hRs : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (((-2 * s : ℝ) • ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) ≤
        4 * (KR * r2) ^ 2 := by
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    calc
      (-2 * s) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) ≤
        4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) := by
            apply mul_le_mul_of_nonneg_right
              (by nlinarith only [hs.1, hs.2])
              (riemannianFiberNormSq_nonneg
                (I := I) (M := M) g 4 2 x _)
      _ ≤ 4 * (KR * r2) ^ 2 := mul_le_mul_of_nonneg_left hR2 (by norm_num)
  rw [topKernel_eq (I := I) (M := M) g T hδ hδZ s]
  have hAB := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
    ((lieDecomposition2 (I := I) (M := M) g T hδ hδZ s).toSection x)
    ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x)
  have hABC := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
    ((lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)).toSection x)
    (((-2 * s : ℝ) • ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x)
  have htarget : (Real.sqrt K0 * r2) ^ 2 = K0 * r2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
  rw [htarget]
  dsimp only [KL, K0, r1, r2] at hL hP2 hR2 hRs ⊢
  simp only [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
    Pi.add_apply] at hAB hABC ⊢
  linarith
omit sigmaCompactSpace in
private theorem top_sub_lap
    (g : SmoothRiemannianMetric I M)
    (C : SmoothCcTensor g 4 2) (U : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 4 2 C
          (iteratedCovGrad (I := I) g 0 2 2 U) -
        rawTensorConnLapSmooth (I := I) g 0 2 U =
      operatorFieldApply (I := I) (M := M) g 4 2
          (C - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)
          (iteratedCovGrad (I := I) g 0 2 2 U) +
        operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g g) U := by
  have hlap : rawTensorConnLapSmooth (I := I) g 0 2 U =
      operatorFieldApply (I := I) (M := M) g 4 2
        (pureTrace g g 2)
        (iteratedCovGrad (I := I) g 0 2 2 U) := by
    apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
      (I := I) (M := M) g U x v
  have hcurv := metricPrincipalDefect_curvature_contraction
    (I := I) (M := M) g g U
  rw [operatorFieldApplication_sub_left] at hcurv
  simp only [iteratedCovGrad_zero] at hcurv
  rw [hlap, operatorFieldApplication_sub_left, ← hcurv]
  abel

noncomputable def ricciConnectionDerivativeTransposedCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm W)
    (ricciConnectionDerivativeCoefficient (I := I) (M := M) g gm)

omit [BoundarylessManifold I M] in
omit sigmaCompactSpace in
theorem ricciCovariantDerivativeConnectionDifferenceLowOrder_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gm P) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  rw [ricciCovariantDerivativeConnectionDifferenceLowOrder, daContr_trans]
  simp only [ricciConnectionDerivativeTransposedCoefficient, operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [operatorFieldApplication_assoc]

omit sigmaCompactSpace in
omit [NeZero (Module.finrank ℝ E)] in
private theorem dagLow_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have hc := connectionDifferenceLowOrderOperator_joint (I := I) (M := M) g T hδ hδZ
  have hd := covGrad_step_jointContMDiffOn (I := I) (M := M)
    g 3 3
    (fun t => connectionDifferenceLowOrderOperator (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ t))
    (metricPerturbationPathDomain δ δ) hc
  have hd' : JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => covGrad (I := I) (M := M) g 3 3
        (connectionDifferenceLowOrderOperator (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t))) := by
    simpa only [Nat.reduceAdd] using hd
  have hp := JointlySmoothCcTensorFamily.const (I := I) (M := M)
    (S := metricPerturbationPathDomain δ δ) g
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hp hd'
  simpa only [ricciConnectionDerivativeCoefficient] using hout

omit sigmaCompactSpace in
theorem ricciConnectionDerivativeTransposedCoefficient_joint
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 3 2 (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  have hA : JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
    have hAraw := daTrans_joint (I := I) (M := M) g T W hδ hδZ
    rw [JointlySmoothCcTensorFamily] at hAraw
    exact hAraw
  have hB := dagLow_joint (I := I) (M := M) g T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hA hB
  simpa only [JointlySmoothCcTensorFamily, ricciConnectionDerivativeTransposedCoefficient] using hout

omit sigmaCompactSpace in
theorem selfLowInt_toModel
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) (x : M) :
    TensorRSSpace.toModel
        ((selfLowInt (I := I) (M := M) g g_bg T hδ_lt hδ hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((pathIntegrand (I := I) (M := M) g g_bg T hδ hδZ s).toSection x) := by
  unfold selfLowInt
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g 2 2 _ _ _ _ _ x

end RicciDeTurckLowOrder

open RicciDeTurckLowOrder

structure LowerScaleActionCoefficients
    (g : SmoothRiemannianMetric I M) where
  zeroOrderCoefficient : SmoothCcTensor g 2 2
  firstOrderCoefficient : SmoothCcTensor g 3 2
  secondOrderCoefficient : SmoothCcTensor g 4 2

noncomputable def LowerScaleActionCoefficients.firstOrderAction
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W +
    operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
      (iteratedCovGrad (I := I) g 0 2 1 W)

noncomputable def LowerScaleActionCoefficients.secondOrderAction
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 4 2 A.secondOrderCoefficient
    (iteratedCovGrad (I := I) g 0 2 2 W)

noncomputable def lowerScaleActionCoefficients
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    LowerScaleActionCoefficients g where
  zeroOrderCoefficient := selfLowInt (I := I) (M := M) g g_bg T
      hδ_lt hδ hδZ + metricPrincipalDefectCurvCoeff (I := I) g g
  firstOrderCoefficient := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
      g g_bg T 0 hδ_lt hδ hδ_lt hδZ
  secondOrderCoefficient := rhsDecompositionTopInt (I := I) (M := M)
      g T hδ_lt hδ hδZ +
    selfTopInt (I := I) (M := M) g T hδ_lt hδ hδZ -
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g

namespace RicciDeTurckLowOrder

theorem secondOrderCoefficient_eq
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ).secondOrderCoefficient =
      rhsDecompositionTopInt (I := I) (M := M)
          g T hδ_lt hδ hδZ +
        selfTopInt (I := I) (M := M) g T hδ_lt hδ hδZ -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g := by
  rfl

theorem zeroOrderCoefficient_eq
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ).zeroOrderCoefficient =
      selfLowInt (I := I) (M := M) g g_bg T hδ_lt hδ hδZ +
        metricPrincipalDefectCurvCoeff (I := I) g g := by
  rfl

theorem firstOrderCoefficient_eq
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T hδ_lt hδ hδZ).firstOrderCoefficient =
      ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
        g g_bg T 0 hδ_lt hδ hδ_lt hδZ := by
  rfl

end RicciDeTurckLowOrder

theorem lowData_split
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      let A := lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ;
        deTurckSmoothRemainder (I := I) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδ -
            deTurckSmoothRemainder (I := I) g g_bg
              (0 : SmoothCcTensor g 0 2)
              (lt_of_le_of_lt hδ_le (by norm_num)) hδZ =
          A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T ∧
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              (A.secondOrderCoefficient.toSection x) ≤
            (K * (δ / (1 - δ) ^ 2)) ^ 2 := by
  obtain ⟨K, hK, hcap⟩ := secondOrderCoefficient_fibre_bound (I := I) (M := M) g
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A := lowerScaleActionCoefficients (I := I) (M := M)
    g g_bg T hδ_lt hδ hδZ
  refine ⟨?_, fun x => by
    simpa only [A, lowerScaleActionCoefficients] using
      hcap T hT hδ_le hδ0 hδ_lt hδ hδZ x⟩
  change
    (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g 0 2 T) -
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg
          (0 : SmoothCcTensor g 0 2) hδ_lt hδZ -
        rawTensorConnLapSmooth (I := I) g 0 2
          (0 : SmoothCcTensor g 0 2)) = _
  have hlap0 : rawTensorConnLapSmooth (I := I) g 0 2
      (0 : SmoothCcTensor g 0 2) = 0 := by
    have hzero := rawTensorConnLapSmooth_sub
      (I := I) (M := M) g 0 2 T T
    rwa [sub_self, sub_self] at hzero
  rw [hlap0, sub_zero]
  rw [show
    (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g 0 2 T) -
      deTurckRHSAtMetricPerturbation (I := I) g g_bg
        (0 : SmoothCcTensor g 0 2) hδ_lt hδZ =
      (deTurckRHSAtMetricPerturbation (I := I) g g_bg T hδ_lt hδ -
        deTurckRHSAtMetricPerturbation (I := I) g g_bg
          (0 : SmoothCcTensor g 0 2) hδ_lt hδZ) -
        rawTensorConnLapSmooth (I := I) g 0 2 T by abel]
  rw [rhs_sub_zero_decomposition (I := I) (M := M)
    g g_bg T hT hδ_lt hδ hδZ]
  rw [zero_order_decomposition_self (I := I) (M := M)
    g g_bg T hT hδ_lt hδ hδZ]
  rw [show
      (operatorFieldApply (I := I) (M := M) g 2 2
          (selfLowInt (I := I) (M := M) g g_bg T
            hδ_lt hδ hδZ) T +
        operatorFieldApply (I := I) (M := M) g 4 2
          (selfTopInt (I := I) (M := M) g T
            hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 2 T) +
        operatorFieldApply (I := I) (M := M) g 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
            g g_bg T 0 hδ_lt hδ hδ_lt hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) +
        operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecompositionTopInt (I := I) (M := M)
            g T hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 2 T)) -
        rawTensorConnLapSmooth (I := I) g 0 2 T =
      (operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecompositionTopInt (I := I) (M := M)
              g T hδ_lt hδ hδZ +
            selfTopInt (I := I) (M := M) g T
              hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 2 T) -
        rawTensorConnLapSmooth (I := I) g 0 2 T) +
      (operatorFieldApply (I := I) (M := M) g 2 2
          (selfLowInt (I := I) (M := M) g g_bg T
            hδ_lt hδ hδZ) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
            g g_bg T 0 hδ_lt hδ hδ_lt hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T)) by
      rw [operatorFieldApplication_add_left]
      abel]
  rw [top_sub_lap (I := I) (M := M) g]
  simp only [lowerScaleActionCoefficients, LowerScaleActionCoefficients.firstOrderAction,
    LowerScaleActionCoefficients.secondOrderAction, operatorFieldApplication_add_left, operatorFieldApplication_sub_left]
  abel

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
