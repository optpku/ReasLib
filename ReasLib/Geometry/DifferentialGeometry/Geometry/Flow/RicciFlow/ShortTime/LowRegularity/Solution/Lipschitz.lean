/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.MetricPath
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.CurvatureRemainder
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.ContractionBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderCommutator
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.PrincipalResidual
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.FirstOrderLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.InteriorProductJetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.SlotIdentities

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance (x : M) :
    ContinuousAdd (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem app_sub_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W V : SmoothCcTensor g 0 r) :
    operatorFieldApply (I := I) (M := M) g r s Φ (W - V) =
      operatorFieldApply (I := I) (M := M) g r s Φ W -
        operatorFieldApply (I := I) (M := M) g r s Φ V := by
  rw [sub_eq_add_neg, operatorFieldApplication_add_right]
  have hneg := operatorFieldApplication_smul_right (I := I) (M := M) g r s
    (-1 : ℝ) Φ V
  simp only [neg_one_smul] at hneg
  rw [hneg]
  rfl

noncomputable def lowerScaleDiff
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    LowerScaleActionCoefficients g :=
  (lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ).firstOrderCoefficientDifference
    (lowerScaleActionCoefficients (I := I) (M := M) g g U hδ_lt hδU hδZ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rhsLow1_sub
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g U 0 hδU hδZ s =
      (-2 : ℝ) •
          (linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g T 0 hδT hδZ s -
            linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g U 0 hδU hδZ s) +
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g) := by
  simp only [ricciDeTurckRemainderFirstOrderCoefficient, smul_sub]
  abel

noncomputable def firstOrderCoefficientDifference
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 3 2
    (fun s =>
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g U 0 hδU hδZ s)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (JointlySmoothCcTensorFamily.sub g
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g T 0 hδT hδZ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g U 0 hδU hδZ))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem firstOrderCoefficientDifference_toModel
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) (x : M) :
    TensorRSSpace.toModel
        ((firstOrderCoefficientDifference (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g g T 0 hδT hδZ s -
          ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g g U 0 hδU hδZ s).toSection x) := by
  unfold firstOrderCoefficientDifference
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g 3 2 _ _ _ _ _ x

theorem lowerScaleActionCoefficients_firstOrderCoefficient_sub
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ).firstOrderCoefficient -
        (lowerScaleActionCoefficients (I := I) (M := M) g g U hδ_lt hδU hδZ).firstOrderCoefficient =
      firstOrderCoefficientDifference (I := I) (M := M) g T U hδ_lt hδT hδU hδZ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hTcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
        T 0 hδT hδZ s)
      (metricPerturbationPathDomain δ δ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g T 0 hδT hδZ) x
  have hUcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
        U 0 hδU hδZ s)
      (metricPerturbationPathDomain δ δ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g U 0 hδU hδZ) x
  have hTint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
          T 0 hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hTcont.mono hSI).intervalIntegrable
  have hUint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
          U 0 hδU hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hUcont.mono hSI).intervalIntegrable
  simp only [lowerScaleActionCoefficients, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, TensorRSSpace.toModel_sub]
  rw [ricciDeTurckRemainderFirstOrderPathIntegral_toModel,
    ricciDeTurckRemainderFirstOrderPathIntegral_toModel,
    firstOrderCoefficientDifference_toModel]
  simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    TensorRSSpace.toModel_sub]
  rw [intervalIntegral.integral_sub hTint hUint]

noncomputable def ricciDeTurckLowOrderDifference
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (fun s =>
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g T hδT hδZ s -
        RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g U hδU hδZ s)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (JointlySmoothCcTensorFamily.sub g
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g T hδT hδZ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g U hδU hδZ))

omit [SigmaCompactSpace M] in
theorem ricciDeTurckLowOrderDifference_toModel
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) (x : M) :
    TensorRSSpace.toModel
        ((ricciDeTurckLowOrderDifference (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g g T hδT hδZ s -
          RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g g U hδU hδZ s).toSection x) := by
  unfold ricciDeTurckLowOrderDifference
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g 2 2 _ _ _ _ _ x

omit [SigmaCompactSpace M] in
theorem RicciDeTurckPairing.lowerScalePathIntegrand_decomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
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
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      ((((-2 : ℝ) •
            RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
              (I := I) (M := M) g gm (s • T) +
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s)) +
        lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
  rw [RicciDeTurckLowOrder.selfLow_good
    (I := I) (M := M) g g T hT hδ_lt hδ hδZ hs]
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Q := deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
    lieDecompositionQ lieDecompositionEps s
  have hlie :
      deTurckLieCoeffField (I := I) (M := M) g gm g +
            lieCorrectionZeroField (I := I) (M := M) g gm g - Q =
        (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g - Q) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm) := by
    rw [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm]
    rw [← tail_base_split (I := I) (M := M) g gm g]
    abel
  calc
    _ = (-2 : ℝ) •
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
            (I := I) (M := M) g gm (s • T) +
        (deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g - Q) := by
      simp only [gm, Q]
      abel
    _ = (-2 : ℝ) •
          RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient
            (I := I) (M := M) g gm (s • T) +
        ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g - Q) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm)) := by
      rw [hlie]
    _ = _ := by
      simp only [sub_self, zero_add, add_zero]
      abel

theorem lowerScaleActionCoefficients_zeroOrderCoefficient_sub
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ).zeroOrderCoefficient -
        (lowerScaleActionCoefficients (I := I) (M := M) g g U hδ_lt hδU hδZ).zeroOrderCoefficient =
      ricciDeTurckLowOrderDifference (I := I) (M := M) g T U hδ_lt hδT hδU hδZ := by
  classical
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hTcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 2 2
      (RicciDeTurckLowOrder.pathIntegrand
        (I := I) (M := M) g g T hδT hδZ)
      (metricPerturbationPathDomain δ δ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g T hδT hδZ)
  have hUcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 2 2
      (RicciDeTurckLowOrder.pathIntegrand
        (I := I) (M := M) g g U hδU hδZ)
      (metricPerturbationPathDomain δ δ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g U hδU hδZ)
  have hInt :
      RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
            g g T hδ_lt hδT hδZ -
          RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
            g g U hδ_lt hδU hδZ =
        ricciDeTurckLowOrderDifference (I := I) (M := M)
          g T U hδ_lt hδT hδU hδZ := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply TensorRSSpace.toModel_injective
    have hTint : IntervalIntegrable
        (fun s : ℝ => TensorRSSpace.toModel
          ((RicciDeTurckLowOrder.pathIntegrand
            (I := I) (M := M) g g T hδT hδZ s).toSection x))
        MeasureTheory.volume 0 1 :=
      ((hTcont x).mono hSI).intervalIntegrable
    have hUint : IntervalIntegrable
        (fun s : ℝ => TensorRSSpace.toModel
          ((RicciDeTurckLowOrder.pathIntegrand
            (I := I) (M := M) g g U hδU hδZ s).toSection x))
        MeasureTheory.volume 0 1 :=
      ((hUcont x).mono hSI).intervalIntegrable
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
    refine (TensorRSSpace.toModel_sub _ _).trans ?_
    rw [RicciDeTurckLowOrder.selfLowInt_toModel,
      RicciDeTurckLowOrder.selfLowInt_toModel]
    rw [← intervalIntegral.integral_sub hTint hUint]
    exact (ricciDeTurckLowOrderDifference_toModel (I := I) (M := M)
      g T U hδ_lt hδT hδU hδZ x).symm
  rw [RicciDeTurckLowOrder.zeroOrderCoefficient_eq, RicciDeTurckLowOrder.zeroOrderCoefficient_eq]
  calc
    (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδT hδZ +
        metricPrincipalDefectCurvCoeff (I := I) g g) -
        (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g U hδ_lt hδU hδZ +
        metricPrincipalDefectCurvCoeff (I := I) g g) =
      RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδT hδZ -
        RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g U hδ_lt hδU hδZ := by
      abel
    _ = ricciDeTurckLowOrderDifference (I := I) (M := M)
        g T U hδ_lt hδT hδU hδZ := hInt

theorem lowerScaleDifference_firstOrderCoefficient
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleDiff (I := I) (M := M) g T U
        hδ_lt hδT hδU hδZ).firstOrderCoefficient =
      firstOrderCoefficientDifference (I := I) (M := M) g T U
        hδ_lt hδT hδU hδZ := by
  simpa only [lowerScaleDiff, LowerScaleActionCoefficients.firstOrderCoefficientDifference] using
    lowerScaleActionCoefficients_firstOrderCoefficient_sub (I := I) (M := M) g T U hδ_lt hδT hδU hδZ

theorem lowerScaleDifference_zeroOrderCoefficient
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleDiff (I := I) (M := M) g T U
        hδ_lt hδT hδU hδZ).zeroOrderCoefficient =
      ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
        hδ_lt hδT hδU hδZ := by
  simpa only [lowerScaleDiff, LowerScaleActionCoefficients.firstOrderCoefficientDifference] using
    lowerScaleActionCoefficients_zeroOrderCoefficient_sub (I := I) (M := M) g T U hδ_lt hδT hδU hδZ

theorem firstOrderCoefficientDifference_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (firstOrderCoefficientDifference (I := I) (M := M) g T U
            (lt_of_le_of_lt hδ_le
              (by norm_num : (1 : ℝ) / 3 < 1))
            hδT hδU hδZ) ≤
        (B0 * D3 +
          B1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖ +
          B1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hkernel⟩ :=
    ricciDeTurckRemainderFirstOrderCoefficient_pairing_h2_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    hTHs hUHs A D3 hA hD3 hT3 hTU3
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let Φ : ℝ → SmoothCcTensor g 3 2 := fun s =>
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s -
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g U 0 hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let B : ℝ := B0 * D3 + B1 * N + B1 * A * N
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B :=
    add_nonneg
      (add_nonneg (mul_nonneg hB0 hD3) (mul_nonneg hB1 hN))
      (mul_nonneg (mul_nonneg hB1 hA) hN)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :
      JointlySmoothCcTensorFamily g 3 2 (metricPerturbationPathDomain δ δ) Φ := by
    dsimp only [Φ]
    exact JointlySmoothCcTensorFamily.sub g
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M)
        g g T 0 hδT hδZ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M)
        g g U 0 hδU hδZ)
  have hpoint :
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ B ^ 2 := by
    intro s hs
    let P : SmoothCcTensor g 0 2 := s • T
    let Q : SmoothCcTensor g 0 2 := s • U
    let gmT : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδT hδZ s
    let gmU : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g U 0 hδU hδZ s
    obtain ⟨hPsymm, hPtie, hδP⟩ :=
      MetricPathCoefficient.radial_geometry g T hT hδ_lt hδT hδZ hs
    obtain ⟨hQsymm, hQtie, hδQ⟩ :=
      MetricPathCoefficient.radial_geometry g U hU hδ_lt hδU hδZ hs
    have hPnorm := MetricPathCoefficient.radial_sobolev_le hs hTHs
    have hQnorm := MetricPathCoefficient.radial_sobolev_le hs hUHs
    have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
    have hPQ3 := MetricPathCoefficient.radial_sub_jet_le hs hTU3
    have hPQ2 := MetricPathCoefficient.radial_sub_sobolev_le
      (T := T) (U := U) (σ := 2) hs (le_refl N)
    have hraw :
        covariantJetNormSq (I := I) (M := M) g 2
            ((-2 : ℝ) •
                (linearizedRicciConnectionDifferenceOrder1CoeffField
                    (I := I) (M := M) g gmT -
                  linearizedRicciConnectionDifferenceOrder1CoeffField
                    (I := I) (M := M) g gmU) +
              (deTurckLieFirstOrderCoeff (I := I) (M := M) g gmT g -
                deTurckLieFirstOrderCoeff (I := I) (M := M) g gmU g)) ≤
          (B0 * D3 +
            B1 * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖) ^ 2 := by
      simpa only [gmT, gmU] using
        hkernel gmT gmU P Q hPsymm hQsymm hPtie hQtie
          hδ_le hδ0 hδP hδQ hδZ hPnorm hQnorm
          A D3 hA hD3 hP3 hPQ3
    have hbase0 :
        0 ≤ B0 * D3 +
          B1 * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ +
          B1 * A * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (P - Q)‖ :=
      add_nonneg
        (add_nonneg (mul_nonneg hB0 hD3)
          (mul_nonneg hB1 (norm_nonneg _)))
        (mul_nonneg (mul_nonneg hB1 hA) (norm_nonneg _))
    have hbase :
        B0 * D3 +
            B1 * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (P - Q)‖ ≤ B := by
      dsimp only [B]
      have h1 := mul_le_mul_of_nonneg_left hPQ2 hB1
      have h2 := mul_le_mul_of_nonneg_left hPQ2 (mul_nonneg hB1 hA)
      dsimp only [N] at h1 h2 ⊢
      linarith
    have hΦeq :
        Φ s =
          (-2 : ℝ) •
              (linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gmT -
                linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gmU) +
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g gmT g -
              deTurckLieFirstOrderCoeff (I := I) (M := M) g gmU g) := by
      dsimp only [Φ, gmT, gmU]
      rw [rhsLow1_sub (I := I) (M := M) g T U hδT hδU hδZ s]
      rfl
    rw [hΦeq]
    exact hraw.trans (pow_le_pow_left₀ hbase0 hbase 2)
  have hpath := pathIntegralCoeffField_jetL2_le
    g 3 2 (Finset.range (2 + 1)) Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := B ^ 2) hpoint
  simpa only [covariantJetNormSq, firstOrderCoefficientDifference, Φ, S, N, B, Nat.reduceAdd,
    hδ_lt] using hpath

private theorem sq_le_one_add_add_sq_sq {A : ℝ} (hA : 0 ≤ A) :
    A ^ 2 ≤ (1 + A + A ^ 2) ^ 2 := by
  nlinarith only [hA, sq_nonneg A, mul_nonneg hA (sq_nonneg A)]

private theorem add_sq_le_two_sq (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith only [sq_nonneg (x - y)]

private theorem affine_pair_sq_le_weight_lip
    (b0 b1 A D pl u : ℝ)
    (hD : D ^ 2 ≤ pl * u) (hAD : A ^ 2 * D ^ 2 ≤ pl * u) :
    (b0 * D + b1 * A * D) ^ 2 ≤
      (2 * b0 ^ 2 + 2 * b1 ^ 2) * (pl * u) := by
  calc
    (b0 * D + b1 * A * D) ^ 2 ≤
        2 * (b0 * D) ^ 2 + 2 * (b1 * A * D) ^ 2 :=
      add_sq_le_two_sq _ _
    _ = 2 * b0 ^ 2 * D ^ 2 + 2 * b1 ^ 2 * (A ^ 2 * D ^ 2) := by ring
    _ ≤ 2 * b0 ^ 2 * (pl * u) + 2 * b1 ^ 2 * (pl * u) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hD (by positivity))
        (mul_le_mul_of_nonneg_left hAD (by positivity))
    _ = (2 * b0 ^ 2 + 2 * b1 ^ 2) * (pl * u) := by ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem ipLowCc_bounds_lip
    (g : SmoothRiemannianMetric I M)
    (C1 C2 J Wb Wm p u : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hJ : 0 ≤ J)
    (WT WU : SmoothCcTensor g 0 1)
    (happ1 : ∀ (Φ : SmoothCcTensor g 3 1) (W : SmoothCcTensor g 2 3),
      covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 1 Φ W) ≤
        C1 * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 1 W)
    (happ2 : ∀ (Φ : SmoothCcTensor g 3 1) (W : SmoothCcTensor g 2 3),
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 1 Φ W) ≤
        C2 * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W)
    (hJdef : covariantJetNormSq (I := I) (M := M) g 2
      (ipLowCoeff (I := I) (M := M) g) = J)
    (hWT : covariantJetNormSq (I := I) (M := M) g 2 WT ≤ Wb * p)
    (hWd : covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) ≤ Wm * (p * u)) :
    covariantJetNormSq (I := I) (M := M) g 2 (ipLowCc (I := I) (M := M) g WT) ≤
        (C2 * J * (Module.finrank ℝ E : ℝ) ^ 2 * Wb) * p ∧
      covariantJetNormSq (I := I) (M := M) g 1 (ipLowCc (I := I) (M := M) g WT) ≤
        (C2 * J * (Module.finrank ℝ E : ℝ) ^ 2 * Wb) * p ∧
      covariantJetNormSq (I := I) (M := M) g 1
        (ipLowCc (I := I) (M := M) g WT - ipLowCc (I := I) (M := M) g WU) ≤
        (C1 * J * (Module.finrank ℝ E : ℝ) ^ 2 * Wm) * (p * u) := by
  let fr : ℝ := Module.finrank ℝ E
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hIp2 : covariantJetNormSq (I := I) (M := M) g 2
      (ipLowCc (I := I) (M := M) g WT) ≤ (C2 * J * fr ^ 2 * Wb) * p := by
    rw [ipLowCc_eq_ccOperatorFieldComp]
    refine (happ2 (ipLowCoeff (I := I) (M := M) g) _).trans ?_
    have hslot : covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 WT) :=
      le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
    calc
      C2 * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 1 2
              (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
          C2 * J * (fr * (fr * (Wb * p))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (le_of_eq hJdef) hC2)
          (le_trans hslot
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hWT hfr) hfr))
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hC2 hJ)
      _ = (C2 * J * fr ^ 2 * Wb) * p := by ring
  refine ⟨hIp2, le_trans (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num) _) hIp2, ?_⟩
  rw [← ipLowCc_sub, ipLowCc_eq_ccOperatorFieldComp]
  refine (happ1 (ipLowCoeff (I := I) (M := M) g) _).trans ?_
  have hslot : covariantJetNormSq (I := I) (M := M) g 1
      (slotExtend (I := I) (M := M) g 1 2
        (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
      fr * (fr * covariantJetNormSq (I := I) (M := M) g 1 (WT - WU)) :=
    le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
      (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
  calc
    C1 * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
        covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 1 2
            (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
        C1 * J * (fr * (fr * (Wm * (p * u)))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (le_of_eq hJdef) hC1)
        (le_trans hslot
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hWd hfr) hfr))
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
        (mul_nonneg hC1 hJ)
    _ = (C1 * J * fr ^ 2 * Wm) * (p * u) := by ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma vb_rank0_smul_lip (x : M) (c : Tensor0SSpace 0 I x) :
    c = Tensor0SSpace.toModel c (fun i : Fin 0 => i.elim0) •
      unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply,
    smul_eq_mul]
  have h1 : Tensor0SSpace.toModel
      (unitTensor (I := I) (M := M) x) v = (1 : ℝ) := rfl
  rw [h1, mul_one]
  congr 1
  funext i
  exact i.elim0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma vbMcd_unit_lip (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (m 0) (m 1)) (m 2) := by
  rw [unitModel]
  rw [show (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀).toSection x
      (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E)
          (E := (TangentSpace I : M → Type _)) x).smulRight
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g₀ x m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma vbPK_slotExt_lip (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Tensor0SSpace 1 I x) :
    Tensor0SSpace.toModel
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 1) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) B) =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Analysis.Spectral.slotExtendPointwise
          (I := I) (M := M) 0 3 x
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀).toSection x)
          B) := by
  classical
  apply ContinuousMultilinearMap.ext
  intro u
  rw [show (u : Fin 4 → E) = Fin.cons (u 0) (Fin.tail u) from
    (Fin.cons_self_tail u).symm]
  rw [Tensor0SSpace.rightProductContinuousLinearMap_apply, Tensor0SSpace.toModel_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply_eval
    (I := I) (M := M) 0 3 x
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀).toSection x)
    B (u 0) (Fin.tail u)]
  have hc : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x B
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)) =
      Tensor0SSpace.toModel B (fun _ : Fin 1 => u 0) •
        unitTensor (I := I) (M := M) x := by
    have h2 := vb_rank0_smul_lip (I := I) (M := M) x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x B
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
    rw [h2]
    congr 1
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
      (T := B) (v0 := u 0) (vs := fun i : Fin 0 => i.elim0)]
    congr 1
    funext k
    fin_cases k
    rfl
  rw [hc, ContinuousLinearMap.map_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀).toSection x)
        (unitTensor (I := I) (M := M) x)) (Fin.tail u) =
      unitModel (I := I) (M := M) g₀ 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) x
        (fun j => Fin.tail u j) from by rw [unitModel]]
  have hm : (fun j => Fin.tail u j) =
      fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (Fin.tail u j)) := by
    funext j
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hm, vbMcd_unit_lip (I := I) (M := M) g₀ g₁ x
    (fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (Fin.tail u j))]
  have hcast : ((Fin.cons (u 0) (Fin.tail u) : Fin 4 → E) ∘
      Fin.castAdd 3) = (fun _ : Fin 1 => u 0) := by
    funext i
    fin_cases i
    rfl
  have hnat : ((Fin.cons (u 0) (Fin.tail u) : Fin 4 → E) ∘
      Fin.natAdd 1) = Fin.tail u := by
    funext j
    have hj : Fin.natAdd 1 j = Fin.succ j := by
      apply Fin.ext
      simp [Fin.natAdd, Fin.succ, Nat.add_comm]
    change Fin.cons (u 0) (Fin.tail u) (Fin.natAdd 1 j) = Fin.tail u j
    rw [hj, Fin.cons_succ]
  rw [hcast, hnat]
  rw [metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g₀ x
    (fun j => Fin.tail u j)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma vbmcd_rel_lip (g₀ g₁ : SmoothRiemannianMetric I M) :
    ∀ (y : M) (d : Tensor0SSpace 1 I y),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 4 I y from
            (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g₀ g₁).toSection y) d) =
        ContinuousMultilinearMap.domDomCongr LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 4 I y from
              (slotExtend (I := I) (M := M) g₀ 0 3
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)).toSection
                  y) d)) := by
  intro y d
  rw [show ((show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 4 I y from
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g₀ g₁).toSection y) d) =
      Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation y
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 1) (q := 3) y
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ y) d) from rfl]
  rw [Tensor0SSpace.reindexContinuousLinearMap_apply, Tensor0SSpace.toModel_ofModel]
  exact congrArg
    (ContinuousMultilinearMap.domDomCongr LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation)
    (vbPK_slotExt_lip (I := I) (M := M) g₀ g₁ y d)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_eq_rsDomDomCongrSection_slotExtend
    (g gm : SmoothRiemannianMetric I M) :
    lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm =
      rsDomDomCongrSection (I := I) (M := M) g 1 4
        LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation
        (slotExtend (I := I) (M := M) g 0 3
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro d
  apply Tensor0SSpace.toModel_injective
  beta_reduce
  rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]
  exact vbmcd_rel_lip (I := I) (M := M) g gm x d

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le
    (g gm : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2 (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) := by
  rw [lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_eq_rsDomDomCongrSection_slotExtend, covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le_of_order
    (g gT gU : SmoothRiemannianMetric I M) (m : ℕ) :
    covariantJetNormSq (I := I) (M := M) g m
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
          lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g m
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) := by
  rw [lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_eq_rsDomDomCongrSection_slotExtend, lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_eq_rsDomDomCongrSection_slotExtend, ← rsDomDomCongr_sub, ← slotExtend_sub,
    covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
          lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) :=
  covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le_of_order g gT gU 2

omit [NeZero (Module.finrank ℝ E)] in
private theorem vbmcd_bounds_lip
    (g gT gU : SmoothRiemannianMetric I M)
    (bm b0 b1 p u : ℝ)
    (hT : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g) ≤
        bm ^ 2 * (2 * p))
    (hU : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) ≤
        bm ^ 2 * (2 * p))
    (hd : covariantJetNormSq (I := I) (M := M) g 1
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) ≤
        (2 * b0 ^ 2 + 2 * b1 ^ 2) * (p * u)) :
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT) ≤
          ((Module.finrank ℝ E : ℝ) * bm ^ 2 * 2) * p ∧
      covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          ((Module.finrank ℝ E : ℝ) * bm ^ 2 * 2) * p ∧
      covariantJetNormSq (I := I) (M := M) g 1
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
          lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          ((Module.finrank ℝ E : ℝ) *
            (2 * b0 ^ 2 + 2 * b1 ^ 2)) * (p * u) := by
  have hfr : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  refine ⟨(covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gT).trans ?_,
    (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gU).trans ?_,
    (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le_of_order g gT gU 1).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hT hfr).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hU hfr).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hd hfr).trans_eq (by ring)

private theorem vb_w_pair_factor_lip
    (C Ct Bt Bs W0 W1 pl2 u : ℝ) :
    2 * (C * (Ct ^ 2 * u) * (Bs ^ 2 * pl2) +
      C * Bt ^ 2 * ((2 * W0 ^ 2 + 2 * W1 ^ 2) * (pl2 * u))) =
      (2 * (C * Ct ^ 2 * Bs ^ 2 +
        C * Bt ^ 2 * (2 * W0 ^ 2 + 2 * W1 ^ 2))) * (pl2 * u) := by
  ring

private theorem vb_outer_factorization_lip
    (C Ct Bt Sin Kv Ki x d n : ℝ) :
    4 * (2 * (C * (Ct ^ 2 * (d ^ 2 + n ^ 2)) * (Sin * (x ^ 2 * x ^ 2)) +
      C * Bt ^ 2 * (2 *
        (Kv * ((x ^ 2 * x ^ 2) * (d ^ 2 + n ^ 2)) +
          Ki * ((x ^ 2 * x ^ 2) * (d ^ 2 + n ^ 2)))))) =
      (4 * (2 * (C * Ct ^ 2 * Sin + C * Bt ^ 2 * (2 * (Kv + Ki))))) *
        (x ^ 4 * (d ^ 2 + n ^ 2)) := by
  ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem vb_outer_bounds_lip
    (g gT gU : SmoothRiemannianMetric I M)
    (C Ct Bt Sin Kv Ki p u : ℝ)
    (hC : 0 ≤ C)
    (LvT LvU : SmoothCcTensor g 4 2) (InT InU : SmoothCcTensor g 2 4)
    (happ : ∀ (Φ : SmoothCcTensor g 4 2) (W : SmoothCcTensor g 2 4),
      covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Φ W) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 1 W)
    (hLvd : covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) ≤ Ct ^ 2 * u)
    (hInT : covariantJetNormSq (I := I) (M := M) g 1 InT ≤ Sin * (p * p))
    (hLvU : covariantJetNormSq (I := I) (M := M) g 2 LvU ≤ Bt ^ 2)
    (hInd : covariantJetNormSq (I := I) (M := M) g 1 (InT - InU) ≤
      2 * (Kv * ((p * p) * u) + Ki * ((p * p) * u)))
    (hFormT : lieCorrectionZeroVectorBundle (I := I) (M := M) g gT =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvT InT)
    (hFormU : lieCorrectionZeroVectorBundle (I := I) (M := M) g gU =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvU InU) :
    covariantJetNormSq (I := I) (M := M) g 1
        (lieCorrectionZeroVectorBundle (I := I) (M := M) g gT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gU) ≤
      4 * (2 * (C * (Ct ^ 2 * u) * (Sin * (p * p)) +
        C * Bt ^ 2 *
          (2 * (Kv * ((p * p) * u) + Ki * ((p * p) * u))))) := by
  have hdel : lieCorrectionZeroVectorBundle (I := I) (M := M) g gT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gU =
      (2 : ℝ) •
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvT InT -
          ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvU InU) := by
    rw [hFormT, hFormU]
    module
  rw [hdel, covariantJetNormSq_smul]
  have houter := covariantJetNormSq_operatorFieldComposition_sub_le hC hC happ happ
    hLvd hInT hLvU hInd
  rw [show ((2 : ℝ) ^ 2) = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left houter (by norm_num)

private theorem amix_pair_factor_one_lip
    (C Ct S Bt M pl u : ℝ) :
    2 * (C * (Ct ^ 2 * u) * (S * pl) + C * Bt ^ 2 * (M * (pl * u))) =
      2 * ((C * Ct ^ 2 * S) * (pl * u) +
        (C * Bt ^ 2 * M) * (pl * u)) := by
  ring

private theorem amix_pair_factor_two_lip
    (C Ct S Bt K L pl u : ℝ) :
    2 * (C * (Ct ^ 2 * u) * (S * (pl * pl)) +
      C * Bt ^ 2 * (2 *
        (K * ((pl * pl) * u) + L * ((pl * pl) * u)))) =
      2 * ((C * Ct ^ 2 * S) * ((pl * pl) * u) +
        (C * Bt ^ 2 * (2 * (K + L))) * ((pl * pl) * u)) := by
  ring

private theorem amix_pair_factor_mixed_lip
    (C12 F S C21 G K L pl u : ℝ) :
    2 * (C12 * (F * (pl * u)) * (S * pl) +
      C21 * (G * pl) * (2 * (K * (pl * u) + L * (pl * u)))) =
      2 * ((C12 * F * S) * ((pl * pl) * u) +
        (C21 * G * (2 * (K + L))) * ((pl * pl) * u)) := by
  ring

private theorem amix_factorization_lip
    (K L x d n : ℝ) :
    2 * (K * ((x ^ 2 * x ^ 2) * (d ^ 2 + n ^ 2)) +
      L * ((x ^ 2 * x ^ 2) * (d ^ 2 + n ^ 2))) =
      (2 * (K + L)) * (x ^ 4 * (d ^ 2 + n ^ 2)) := by
  ring

/-- The vector bundle contribution to the zero order Lie correction. -/
abbrev RicciDeTurckLowOrder.vectorBundleAlongPath (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient g 2 2 :=
  MetricPathCoefficient.along g (lieCorrectionZeroVectorBundle g)

/-- The mixed connection part of the zero order Lie correction. -/
abbrev RicciDeTurckLowOrder.mixedConnectionAlongPath (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient g 2 2 :=
  MetricPathCoefficient.along g (fun gm => lieCorrectionZeroMixedConnection g gm g)

/-- Each half of the mixed connection term, with the four input slots permuted. -/
abbrev RicciDeTurckLowOrder.mixedConnectionHalfAlongPath (g : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) : MetricPathCoefficient g 2 2 :=
  MetricPathCoefficient.along g
    (fun gm => lieCorrectionZeroMixedConnectionHalfExpansion g gm g σ)

/-- The full mixed connection estimate follows at every order from the
uniform estimate for a half term, using its two output permutations. -/
theorem RicciDeTurckLowOrder.mixedConnectionAlongPath_bound
    (g : SmoothRiemannianMetric I M) {m : ℕ} {weight : ℝ → ℝ → ℝ → ℝ}
    (h : MetricPathCoefficient.HasUniformJetDifferenceBound
      (RicciDeTurckLowOrder.mixedConnectionHalfAlongPath g) m weight) :
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g).HasJetDifferenceBound m
      (fun b x d n => b * weight x d n) := by
  let σ := LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  refine MetricPathCoefficient.HasUniformJetDifferenceBound.smul_add
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g) h 2 σ
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * σ) ?_
  intro T δ hT hZ s
  exact lieCorrectionZeroMixedConnection_eq_expansion g
    (metricPerturbationPath g T 0 hT hZ s) g

private theorem vb_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.vectorBundleAlongPath g).HasFirstOrderDifferenceBound := by
  obtain ⟨Cout, hCout, happOut, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 4 2 (Or.inl rfl)
  obtain ⟨Cin1, hCin1, happIn1, happIn12⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 1 4 (Or.inl rfl)
  obtain ⟨Cip1, hCip1, happIp1, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 3 1 (Or.inl rfl)
  obtain ⟨Cip2, hCip2, happIp2⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 1
  obtain ⟨Cw1, hCw1, happW1, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 3 1 (Or.inl rfl)
  obtain ⟨Cw2, hCw2, happW2⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  obtain ⟨ρ, hρ0, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct1, Bt1, hCt1, hBt1, ht1⟩ := traceBounds 1
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2⟩ := traceBounds 2
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h1 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound
      (I := I) (M := M) hDim g (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨W0, W1, hW0, hW1, hwxip⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound
      (I := I) (M := M) hDim g (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bs, hBs, hwxib⟩ := exists_metricLoweredConnectionDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set Jp : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g)
    with hJpdef
  have hJp : 0 ≤ Jp := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  let Wb : ℝ → ℝ := fun R => Cw2 * Bt1 ^ 2 * (Bs R) ^ 2
  let Wm : ℝ → ℝ := fun R =>
    2 * (Cw1 * Ct1 ^ 2 * (Bs R) ^ 2 +
      Cw1 * Bt1 ^ 2 * (2 * (W0 R) ^ 2 + 2 * (W1 R) ^ 2))
  let Ib : ℝ → ℝ := fun R => Cip2 * Jp * fr ^ 2 * Wb R
  let Im : ℝ → ℝ := fun R => Cip1 * Jp * fr ^ 2 * Wm R
  let Vb : ℝ → ℝ := fun R => fr * (Bm R) ^ 2 * 2
  let Vd : ℝ → ℝ := fun R => fr * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2)
  let Sin : ℝ → ℝ := fun R => Cin1 * Vb R * Ib R
  let K1 : ℝ → ℝ := fun R => Cout * Ct2 ^ 2 * Sin R
  let K2 : ℝ → ℝ := fun R => Cout * Bt2 ^ 2 *
    (2 * (Cin1 * Vd R * Ib R + Cin1 * Vb R * Im R))
  let B : ℝ → ℝ := fun R => 4 * (2 * (K1 R + K2 R))
  have hWb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wb R := fun R _ =>
    mul_nonneg (mul_nonneg hCw2 (sq_nonneg Bt1)) (sq_nonneg (Bs R))
  have hWm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wm R := fun R _ =>
    mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (mul_nonneg hCw1 (sq_nonneg Ct1)) (sq_nonneg (Bs R)))
        (mul_nonneg (mul_nonneg hCw1 (sq_nonneg Bt1))
          (add_nonneg
            (mul_nonneg (by norm_num) (sq_nonneg (W0 R)))
            (mul_nonneg (by norm_num) (sq_nonneg (W1 R))))))
  have hIb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ib R := fun R hR =>
    mul_nonneg
      (mul_nonneg (mul_nonneg hCip2 hJp) (sq_nonneg fr))
      (hWb R hR)
  have hIm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Im R := fun R hR =>
    mul_nonneg
      (mul_nonneg (mul_nonneg hCip1 hJp) (sq_nonneg fr))
      (hWm R hR)
  have hVb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vb R := fun R _ =>
    mul_nonneg (mul_nonneg hfr (sq_nonneg (Bm R))) (by norm_num)
  have hVd : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vd R := fun R _ =>
    mul_nonneg hfr
      (add_nonneg
        (mul_nonneg (by norm_num) (sq_nonneg (B0m R)))
        (mul_nonneg (by norm_num) (sq_nonneg (B1m R))))
  have hSin : ∀ R : ℝ, 0 ≤ R → 0 ≤ Sin R := fun R hR =>
    mul_nonneg (mul_nonneg hCin1 (hVb R hR)) (hIb R hR)
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _)) (hSin R hR)
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (mul_nonneg hCin1 (hVd R hR)) (hIb R hR))
        (mul_nonneg (mul_nonneg hCin1 (hVb R hR)) (hIm R hR))))
  refine ⟨ρ, B, hρ0, ?_, ?_⟩
  · intro R hR
    simp only [B]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK2 R hR)))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  obtain ⟨hQsymm, hQtie, hδQ, hQ2, hQ3, hQn⟩ :=
    MetricPathCoefficient.radial_bounds g U hU hδ_lt hδU hδZ hU2 hU3 hUn hs
  obtain ⟨hPQ2, hPQn⟩ := MetricPathCoefficient.radial_sub_bounds hs hTU2 hTUn
  set pl2 : ℝ := (1 + A + A ^ 2) ^ 2 with hpl2
  have hb1 : (1 : ℝ) ≤ 1 + A + A ^ 2 := by
    calc
      (1 : ℝ) ≤ 1 + A := le_add_of_nonneg_right hA
      _ ≤ 1 + A + A ^ 2 := le_add_of_nonneg_right (sq_nonneg A)
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (1 + A + A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le_one hb1 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : A ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact sq_le_one_add_add_sq_sq hA
  have h1A : (1 + A) ^ 2 ≤ 2 * pl2 := by
    rw [hpl2]
    calc
      (1 + A) ^ 2 ≤ (1 + A + A ^ 2) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg zero_le_one hA)
          (le_add_of_nonneg_right (sq_nonneg A)) 2
      _ = 1 * (1 + A + A ^ 2) ^ 2 := (one_mul _).symm
      _ ≤ 2 * (1 + A + A ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  set u : ℝ := D2 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hD2u : D2 ^ 2 ≤ pl2 * u := by
    have h1 : D2 ^ 2 ≤ u := by
      rw [hu]
      exact le_add_of_nonneg_right (sq_nonneg N)
    calc D2 ^ 2 ≤ u := h1
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hA2D : A ^ 2 * D2 ^ 2 ≤ pl2 * u := by
    have h1 : A ^ 2 * D2 ^ 2 ≤ pl2 * D2 ^ 2 :=
      mul_le_mul_of_nonneg_right hplA2 (sq_nonneg _)
    have h2 : pl2 * D2 ^ 2 ≤ pl2 * u := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg N)) hpl20
    exact h1.trans h2
  have hpairfold : ∀ b0 b1 : ℝ,
      (b0 * D2 + b1 * A * D2) ^ 2 ≤
        (2 * b0 ^ 2 + 2 * b1 ^ 2) * (pl2 * u) := by
    intro b0 b1
    have hstep : (b0 * D2 + b1 * A * D2) ^ 2 ≤
        2 * b0 ^ 2 * D2 ^ 2 + 2 * b1 ^ 2 * (A ^ 2 * D2 ^ 2) := by
      calc
        (b0 * D2 + b1 * A * D2) ^ 2 ≤
            2 * (b0 * D2) ^ 2 + 2 * (b1 * A * D2) ^ 2 :=
          add_sq_le_two_sq _ _
        _ = 2 * b0 ^ 2 * D2 ^ 2 +
            2 * b1 ^ 2 * (A ^ 2 * D2 ^ 2) := by ring
    refine hstep.trans ?_
    have e1 : 2 * b0 ^ 2 * D2 ^ 2 ≤ 2 * b0 ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hD2u (by positivity)
    have e2 : 2 * b1 ^ 2 * (A ^ 2 * D2 ^ 2) ≤ 2 * b1 ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hA2D (by positivity)
    calc
      2 * b0 ^ 2 * D2 ^ 2 + 2 * b1 ^ 2 * (A ^ 2 * D2 ^ 2) ≤
          2 * b0 ^ 2 * (pl2 * u) + 2 * b1 ^ 2 * (pl2 * u) :=
        add_le_add e1 e2
      _ = (2 * b0 ^ 2 + 2 * b1 ^ 2) * (pl2 * u) := by ring
  set cdT : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmT with hcdT
  set cdU : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmU with hcdU
  set Tr1T : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gmT 1 (Equiv.refl (Fin 3)) with hTr1T
  set Tr1U : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gmU 1 (Equiv.refl (Fin 3)) with hTr1U
  set WT : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmT g with hWTdef
  set WU : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmU g with hWUdef
  set IpT : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WT with hIpT
  set IpU : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WU with hIpU
  set VmT : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmT with hVmT
  set VmU : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmU with hVmU
  set LvT : SmoothCcTensor g 4 2 := reindexedCometricDoubleTrace (I := I) (M := M) g gmT with hLvT
  set LvU : SmoothCcTensor g 4 2 := reindexedCometricDoubleTrace (I := I) (M := M) g gmU with hLvU
  set InT : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmT IpT with hInT
  set InU : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmU IpU with hInU
  have hPQsq : ‖ccTensorToHs g 2 2 (P - Q)‖ ^ 2 ≤ u :=
    (pow_le_pow_left₀ (norm_nonneg _) hPQn 2).trans (le_add_of_nonneg_left (sq_nonneg D2))
  obtain ⟨htp1', htb1'⟩ := ht1.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp2', htb2'⟩ := ht2.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g) ≤
        (Bm R) ^ 2 * (2 * pl2) := by
    refine (hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP R A hR hA hP2 hP3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1A (sq_nonneg _)
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
        (Bm R) ^ 2 * (2 * pl2) := by
    refine (hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ R A hR hA hQ2 hQ3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1A (sq_nonneg _)
  have hmpd : covariantJetNormSq (I := I) (M := M) g 1
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g -
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
        (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) * (pl2 * u) := by
    exact (hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R A D2 hR hA hD2 hQ2 hP3 hPQ2).trans
      (hpairfold (B0m R) (B1m R))
  have hcdT2 : covariantJetNormSq (I := I) (M := M) g 2 cdT ≤ (Bs R) ^ 2 * pl2 := by
    rw [hcdT, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT]
    refine (hwxib gmT P hPsymm hPtie hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hplA2 (sq_nonneg _)
  have hcdT1 : covariantJetNormSq (I := I) (M := M) g 1 cdT ≤ (Bs R) ^ 2 * pl2 :=
    le_trans (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num) cdT) hcdT2
  have hcdd1 : covariantJetNormSq (I := I) (M := M) g 1 (cdT - cdU) ≤
      (2 * (W0 R) ^ 2 + 2 * (W1 R) ^ 2) * (pl2 * u) := by
    rw [hcdT, hcdU, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT,
      ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmU]
    exact (hwxip gmT gmU g P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R A D2 hR hA hD2 hQ2 hP3 hPQ2).trans
      (hpairfold (W0 R) (W1 R))
  have hTr1U2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1U ≤ Bt1 ^ 2 := by
    rw [hTr1U, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.2
  have hTr1T2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1T ≤ Bt1 ^ 2 := by
    rw [hTr1T, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.1
  have hTr1d2 : covariantJetNormSq (I := I) (M := M) g 2 (Tr1T - Tr1U) ≤ Ct1 ^ 2 * u := by
    rw [hTr1T, hTr1U, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp1'
  have hWTform : WT = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1T cdT := by
    rw [hWTdef, hTr1T, hcdT, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWUform : WU = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1U cdU := by
    rw [hWUdef, hTr1U, hcdU, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWT2 : covariantJetNormSq (I := I) (M := M) g 2 WT ≤ Wb R * pl2 := by
    rw [hWTform]
    refine (happW2 Tr1T cdT).trans ?_
    calc
      Cw2 * covariantJetNormSq (I := I) (M := M) g 2 Tr1T *
          covariantJetNormSq (I := I) (M := M) g 2 cdT ≤
          Cw2 * Bt1 ^ 2 * ((Bs R) ^ 2 * pl2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTr1T2 hCw2) hcdT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g cdT)
          (mul_nonneg hCw2 (sq_nonneg _))
      _ = Wb R * pl2 := by simp only [Wb]; ac_rfl
  have hWd1 : covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) ≤ Wm R * (pl2 * u) := by
    rw [hWTform, hWUform]
    refine (covariantJetNormSq_operatorFieldComposition_sub_le hCw1 hCw1 happW1 happW1
      hTr1d2 hcdT1 hTr1U2 hcdd1).trans ?_
    simp only [Wm]
    exact le_of_eq (vb_w_pair_factor_lip Cw1 Ct1 Bt1 (Bs R)
      (W0 R) (W1 R) pl2 u)
  obtain ⟨hIpT2', hIpT1', hIpd1'⟩ :=
    ipLowCc_bounds_lip (I := I) (M := M) g Cip1 Cip2 Jp
      (Wb R) (Wm R) pl2 u hCip1 hCip2 hJp WT WU
      happIp1 happIp2 hJpdef.symm hWT2 hWd1
  have hIpT2 : covariantJetNormSq (I := I) (M := M) g 2 IpT ≤ Ib R * pl2 := by
    rw [hIpT]
    simpa only [Ib, hfrdef] using hIpT2'
  have hIpT1 : covariantJetNormSq (I := I) (M := M) g 1 IpT ≤ Ib R * pl2 := by
    rw [hIpT]
    simpa only [Ib, hfrdef] using hIpT1'
  have hIpd1 : covariantJetNormSq (I := I) (M := M) g 1 (IpT - IpU) ≤ Im R * (pl2 * u) := by
    rw [hIpT, hIpU]
    simpa only [Im, hfrdef] using hIpd1'
  obtain ⟨hVmT2', hVmU2', hVmd1'⟩ :=
    vbmcd_bounds_lip (I := I) (M := M) g gmT gmU
      (Bm R) (B0m R) (B1m R) pl2 u hmbT hmbU hmpd
  have hVmT2 : covariantJetNormSq (I := I) (M := M) g 2 VmT ≤ Vb R * pl2 := by
    rw [hVmT]
    simpa only [Vb, hfrdef] using hVmT2'
  have hVmU2 : covariantJetNormSq (I := I) (M := M) g 2 VmU ≤ Vb R * pl2 := by
    rw [hVmU]
    simpa only [Vb, hfrdef] using hVmU2'
  have hVmd1 : covariantJetNormSq (I := I) (M := M) g 1 (VmT - VmU) ≤ Vd R * (pl2 * u) := by
    rw [hVmT, hVmU]
    simpa only [Vd, hfrdef] using hVmd1'
  have hInT1 : covariantJetNormSq (I := I) (M := M) g 1 InT ≤ Sin R * (pl2 * pl2) := by
    rw [hInT]
    exact (covariantJetNormSq_operatorFieldComposition_le_of_bound hCin1
      (happIn1 _ _) hVmT2 hIpT1).trans_eq (by dsimp only [Sin]; ring)
  have hInd1 : covariantJetNormSq (I := I) (M := M) g 1 (InT - InU) ≤
      2 * ((Cin1 * Vd R * Ib R) * ((pl2 * pl2) * u) +
        (Cin1 * Vb R * Im R) * ((pl2 * pl2) * u)) := by
    rw [hInT, hInU]
    exact (covariantJetNormSq_operatorFieldComposition_sub_le hCin1 hCin1 happIn12 happIn1
      hVmd1 hIpT2 hVmU2 hIpd1).trans_eq (by ring)
  have hLvd2 : covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) ≤ Ct2 ^ 2 * u := by
    rw [hLvT, hLvU, reindexedCometricDoubleTrace_eq_pureTrace,
      reindexedCometricDoubleTrace_eq_pureTrace]
    exact htp2'
  have hLvU2 : covariantJetNormSq (I := I) (M := M) g 2 LvU ≤ Bt2 ^ 2 := by
    rw [hLvU, reindexedCometricDoubleTrace_eq_pureTrace]
    exact htb2'.2
  have hFormT : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvT InT := by
    rw [hLvT, hInT, hVmT, hIpT, hWTdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  have hFormU : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvU InU := by
    rw [hLvU, hInU, hVmU, hIpU, hWUdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU) ≤
        4 * (2 * (Cout * (Ct2 ^ 2 * u) * (Sin R * (pl2 * pl2)) +
          Cout * Bt2 ^ 2 *
            (2 * ((Cin1 * Vd R * Ib R) * ((pl2 * pl2) * u) +
              (Cin1 * Vb R * Im R) * ((pl2 * pl2) * u))))) :=
      vb_outer_bounds_lip (I := I) (M := M) g gmT gmU
        Cout Ct2 Bt2 (Sin R) (Cin1 * Vd R * Ib R) (Cin1 * Vb R * Im R)
        pl2 u hCout
        LvT LvU InT InU happOut hLvd2 hInT1 hLvU2 hInd1 hFormT hFormU
    _ = B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
      simp only [B, K1, K2, hpl2, hu]
      exact vb_outer_factorization_lip Cout Ct2 Bt2 (Sin R)
        (Cin1 * Vd R * Ib R) (Cin1 * Vb R * Im R) (1 + A + A ^ 2) D2 N

private theorem amixHalf_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient.HasUniformJetDifferenceBound
      (RicciDeTurckLowOrder.mixedConnectionHalfAlongPath g) 1
      (fun A D N => (1 + A + A ^ 2) ^ 4 * (D ^ 2 + N ^ 2)) := by
  obtain ⟨Ca1, hCa1, happ1, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 4 2 (Or.inl rfl)
  obtain ⟨Ca2, hCa2, happ2, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 6 4 (Or.inl rfl)
  obtain ⟨Ca3, hCa3, happ3, happ3f⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 3 6 (Or.inl rfl)
  obtain ⟨Ca4, hCa4, happ4, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 5 3 (Or.inl rfl)
  obtain ⟨Ca4b, hCa4b, happ4b⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨ρ, hρ0, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2⟩ := traceBounds 2
  obtain ⟨Ct3, Bt3, hCt3, hBt3, ht3⟩ := traceBounds 3
  obtain ⟨Ct4, Bt4, hCt4, hBt4, ht4⟩ := traceBounds 4
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h1 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  let S5b : ℝ → ℝ := fun R => fr ^ 2 * (Bm R) ^ 2 * 2
  let S4b : ℝ → ℝ := fun R => Ca4b * (Bt3 ^ 2) * S5b R
  let S4b1 : ℝ → ℝ := fun R => Ca4 * (Bt3 ^ 2) * S5b R
  let S3b : ℝ → ℝ := fun R =>
    Ca3 * (fr ^ 3 * (Bm R) ^ 2 * 2) * S4b1 R
  let S2b : ℝ → ℝ := fun R => Ca2 * (Bt4 ^ 2) * S3b R
  let M5 : ℝ → ℝ := fun R =>
    fr ^ 2 * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2)
  let K5 : ℝ → ℝ := fun R => Ca4 * (Bt3 ^ 2) * M5 R
  let K4 : ℝ → ℝ := fun R => Ca4 * (Ct3 ^ 2) * S5b R
  let K3 : ℝ → ℝ := fun R =>
    Ca3 * (fr ^ 3 * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2)) * S4b R
  let K34 : ℝ → ℝ := fun R =>
    Ca3 * (fr ^ 3 * (Bm R) ^ 2 * 2) * (2 * (K4 R + K5 R))
  let K2 : ℝ → ℝ := fun R => Ca2 * (Ct4 ^ 2) * S3b R
  let K23 : ℝ → ℝ := fun R =>
    Ca2 * (Bt4 ^ 2) * (2 * (K3 R + K34 R))
  let K1 : ℝ → ℝ := fun R => Ca1 * (Ct2 ^ 2) * S2b R
  let K12 : ℝ → ℝ := fun R =>
    Ca1 * (Bt2 ^ 2) * (2 * (K2 R + K23 R))
  let B : ℝ → ℝ := fun R => 2 * (K1 R + K12 R)
  have hS5b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S5b R := fun R hR => by
    have := hBm R hR
    positivity
  have hS4b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S4b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4b (sq_nonneg _)) (hS5b R hR)
  have hS4b1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S4b1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hS3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S3b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (by positivity)) (hS4b1 R hR)
  have hS2b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    positivity
  have hK5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K5 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hM5 R hR)
  have hK4 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K4 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (by positivity)) (hS4b R hR)
  have hK34 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K34 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (by positivity))
      (mul_nonneg (by norm_num) (add_nonneg (hK4 R hR) (hK5 R hR)))
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hK23 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K23 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK3 R hR) (hK34 R hR)))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _)) (hS2b R hR)
  have hK12 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K12 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK2 R hR) (hK23 R hR)))
  refine ⟨ρ, B, hρ0, ?_, ?_⟩
  · intro R hR
    simp only [B]
    exact mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK12 R hR))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn s hs σlast
  dsimp only [RicciDeTurckLowOrder.mixedConnectionHalfAlongPath, MetricPathCoefficient.along]
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  obtain ⟨hQsymm, hQtie, hδQ, hQ2, hQ3, hQn⟩ :=
    MetricPathCoefficient.radial_bounds g U hU hδ_lt hδU hδZ hU2 hU3 hUn hs
  obtain ⟨hPQ2, hPQn⟩ := MetricPathCoefficient.radial_sub_bounds hs hTU2 hTUn
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  set pl2 : ℝ := (1 + A + A ^ 2) ^ 2 with hpl2
  have hb1 : (1 : ℝ) ≤ 1 + A + A ^ 2 := by
    calc
      (1 : ℝ) ≤ 1 + A := le_add_of_nonneg_right hA
      _ ≤ 1 + A + A ^ 2 := le_add_of_nonneg_right (sq_nonneg A)
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (1 + A + A ^ 2) ^ 2 :=
        pow_le_pow_left₀ zero_le_one hb1 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : A ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact sq_le_one_add_add_sq_sq hA
  have h1A : (1 + A) ^ 2 ≤ 2 * pl2 := by
    rw [hpl2]
    calc
      (1 + A) ^ 2 ≤ (1 + A + A ^ 2) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg zero_le_one hA)
          (le_add_of_nonneg_right (sq_nonneg A)) 2
      _ = 1 * (1 + A + A ^ 2) ^ 2 := (one_mul _).symm
      _ ≤ 2 * (1 + A + A ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  set u : ℝ := D2 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2 mcdT ≤
      (Bm R) ^ 2 * (2 * pl2) := by
    rw [hmT]
    refine (hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP
      R A hR hA hP2 hP3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1A (sq_nonneg _)
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2 mcdU ≤
      (Bm R) ^ 2 * (2 * pl2) := by
    rw [hmU]
    refine (hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ
      R A hR hA hQ2 hQ3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1A (sq_nonneg _)
  have hD2u : D2 ^ 2 ≤ pl2 * u := by
    have h1 : D2 ^ 2 ≤ u := by
      rw [hu]
      exact le_add_of_nonneg_right (sq_nonneg N)
    calc
      D2 ^ 2 ≤ u := h1
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hA2D : A ^ 2 * D2 ^ 2 ≤ pl2 * u := by
    calc
      A ^ 2 * D2 ^ 2 ≤ pl2 * D2 ^ 2 :=
        mul_le_mul_of_nonneg_right hplA2 (sq_nonneg _)
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_left
        (by rw [hu]; exact le_add_of_nonneg_right (sq_nonneg N)) hpl20
  have hmpd : covariantJetNormSq (I := I) (M := M) g 1 (mcdT - mcdU) ≤
      (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) * (pl2 * u) := by
    have h := hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R A D2 hR hA hD2 hQ2 hP3 hPQ2
    rw [hmT, hmU]
    exact h.trans (affine_pair_sq_le_weight_lip
      (B0m R) (B1m R) A D2 pl2 u hD2u hA2D)
  have hPQsq : ‖ccTensorToHs g 2 2 (P - Q)‖ ^ 2 ≤ u :=
    (pow_le_pow_left₀ (norm_nonneg _) hPQn 2).trans (le_add_of_nonneg_left (sq_nonneg D2))
  obtain ⟨htp2', htb2'⟩ := ht2.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp3', htb3'⟩ := ht3.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp4', htb4'⟩ := ht4.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  set S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdT with hS5Tdef
  set S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdU with hS5Udef
  set S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace g gmT 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5T
    with hS4Tdef
  set S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace g gmU 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5U
    with hS4Udef
  set E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdT with hE3Tdef
  set E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdU with hE3Udef
  set S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T with hS3Tdef
  set S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U with hS3Udef
  set S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace g gmT 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3T
    with hS2Tdef
  set S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace g gmU 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3U
    with hS2Udef
  have hHalfT : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace g gmT 2 σlast) S2T := rfl
  have hHalfU : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace g gmU 2 σlast) S2U := rfl
  have hmcdT1 : covariantJetNormSq (I := I) (M := M) g 1 mcdT ≤
      (Bm R) ^ 2 * (2 * pl2) :=
    le_trans (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num) mcdT) hmbT
  have hS5T1 : covariantJetNormSq (I := I) (M := M) g 1 S5T ≤
      S5b R * pl2 := by
    rw [hS5Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 0 3 mcdT) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 1 mcdT) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((Bm R) ^ 2 * (2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmcdT1 hfr) hfr
      _ = S5b R * pl2 := by simp only [S5b]; ring
  have hS5T2 : covariantJetNormSq (I := I) (M := M) g 2 S5T ≤
      S5b R * pl2 := by
    rw [hS5Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((Bm R) ^ 2 * (2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmbT hfr) hfr
      _ = S5b R * pl2 := by simp only [S5b]; ring
  have hE3T2 : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤
      fr ^ 3 * (Bm R) ^ 2 * 2 * pl2 := by
    rw [hE3Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdT))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * (2 * pl2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbT hfr) hfr) hfr
      _ = fr ^ 3 * (Bm R) ^ 2 * 2 * pl2 := by ring
  have hE3U2 : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤
      fr ^ 3 * (Bm R) ^ 2 * 2 * pl2 := by
    rw [hE3Udef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * (2 * pl2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbU hfr) hfr) hfr
      _ = fr ^ 3 * (Bm R) ^ 2 * 2 * pl2 := by ring
  have hS4T1 : covariantJetNormSq (I := I) (M := M) g 1 S4T ≤
      S4b1 R * pl2 := by
    rw [hS4Tdef]
    refine (happ4 _ S5T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 3 2
      LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.1
    calc
      Ca4 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gmT 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) *
        covariantJetNormSq (I := I) (M := M) g 1 S5T ≤
        Ca4 * Bt3 ^ 2 * (S5b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa4) hS5T1
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCa4 (sq_nonneg _))
      _ = S4b1 R * pl2 := by simp only [S4b1]; ring
  have hS4T2 : covariantJetNormSq (I := I) (M := M) g 2 S4T ≤
      S4b R * pl2 := by
    rw [hS4Tdef]
    refine (happ4b _ S5T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 3 2
      LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.1
    calc
      Ca4b * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gmT 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) *
        covariantJetNormSq (I := I) (M := M) g 2 S5T ≤
        Ca4b * Bt3 ^ 2 * (S5b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa4b) hS5T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa4b (sq_nonneg _))
      _ = S4b R * pl2 := by simp only [S4b]; ring
  have hS3T1 : covariantJetNormSq (I := I) (M := M) g 1 S3T ≤
      S3b R * (pl2 * pl2) := by
    rw [hS3Tdef]
    refine (happ3 E3T S4T).trans ?_
    calc
      Ca3 * covariantJetNormSq (I := I) (M := M) g 2 E3T *
        covariantJetNormSq (I := I) (M := M) g 1 S4T ≤
        Ca3 * (fr ^ 3 * (Bm R) ^ 2 * 2 * pl2) * (S4b1 R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hE3T2 hCa3) hS4T1
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCa3 (by positivity))
      _ = S3b R * (pl2 * pl2) := by simp only [S3b]; ring
  have hS2T1 : covariantJetNormSq (I := I) (M := M) g 1 S2T ≤
      S2b R * (pl2 * pl2) := by
    rw [hS2Tdef]
    refine (happ2 _ S3T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 4 2
      LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.1
    calc
      Ca2 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gmT 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) *
        covariantJetNormSq (I := I) (M := M) g 1 S3T ≤
        Ca2 * Bt4 ^ 2 * (S3b R * (pl2 * pl2)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa2) hS3T1
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCa2 (sq_nonneg _))
      _ = S2b R * (pl2 * pl2) := by simp only [S2b]; ring
  have hdel5 : S5T - S5U =
      slotExtend (I := I) (M := M) g 1 4
        (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) := by
    rw [hS5Tdef, hS5Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdU =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdU) from rfl,
      slotExtend_sub, slotExtend_sub]
  have hd5 : covariantJetNormSq (I := I) (M := M) g 1 (S5T - S5U) ≤
      M5 R * (pl2 * u) := by
    rw [hdel5]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 1 (mcdT - mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) *
          (pl2 * u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmpd hfr) hfr
      _ = M5 R * (pl2 * u) := by simp only [M5]; ring
  have htrd3 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour -
        reindexedPureTrace g gmU 3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤
      Ct3 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp3'
  have htrU3 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmU 3
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤ Bt3 ^ 2 :=
    (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 3 2
      LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.2
  have hd4 : covariantJetNormSq (I := I) (M := M) g 1 (S4T - S4U) ≤
      2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
    rw [hS4Tdef, hS4Udef]
    refine (covariantJetNormSq_operatorFieldComposition_sub_le hCa4 hCa4 happ4 happ4
      htrd3 hS5T1 htrU3 hd5).trans ?_
    simp only [K4, K5]
    exact le_of_eq (amix_pair_factor_one_lip Ca4 Ct3 (S5b R) Bt3
      (M5 R) pl2 u)
  have hdelE3 : E3T - E3U =
      slotExtend (I := I) (M := M) g 2 5
        (slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) := by
    rw [hE3Tdef, hE3Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) from rfl,
      slotExtend_sub, slotExtend_sub, slotExtend_sub]
  have hdE31 : covariantJetNormSq (I := I) (M := M) g 1 (E3T - E3U) ≤
      fr ^ 3 * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) * (pl2 * u) := by
    rw [hdelE3]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 1
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr *
          covariantJetNormSq (I := I) (M := M) g 1 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) *
          (pl2 * u)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmpd hfr) hfr) hfr
      _ = fr ^ 3 * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2) * (pl2 * u) := by
        ring
  have hd3 : covariantJetNormSq (I := I) (M := M) g 1 (S3T - S3U) ≤
      2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)) := by
    rw [hS3Tdef, hS3Udef]
    refine (covariantJetNormSq_operatorFieldComposition_sub_le hCa3 hCa3 happ3f happ3
      hdE31 hS4T2 hE3U2 hd4).trans ?_
    simp only [K3, K34]
    exact le_of_eq (amix_pair_factor_mixed_lip Ca3
      (fr ^ 3 * (2 * (B0m R) ^ 2 + 2 * (B1m R) ^ 2)) (S4b R)
      Ca3 (fr ^ 3 * (Bm R) ^ 2 * 2) (K4 R) (K5 R) pl2 u)
  have htrd4 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne -
        reindexedPureTrace g gmU 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤
      Ct4 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp4'
  have htrU4 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmU 4
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤ Bt4 ^ 2 :=
    (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 4 2
      LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.2
  have hd2 : covariantJetNormSq (I := I) (M := M) g 1 (S2T - S2U) ≤
      2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)) := by
    rw [hS2Tdef, hS2Udef]
    refine (covariantJetNormSq_operatorFieldComposition_sub_le hCa2 hCa2 happ2 happ2
      htrd4 hS3T1 htrU4 hd3).trans ?_
    simp only [K2, K23]
    exact le_of_eq (amix_pair_factor_two_lip Ca2 Ct4 (S3b R) Bt4
      (K3 R) (K34 R) pl2 u)
  have htrd2 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 2 σlast -
        reindexedPureTrace g gmU 2 σlast) ≤
      Ct2 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp2'
  have htrU2 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmU 2 σlast) ≤ Bt2 ^ 2 :=
    (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 2 2 σlast).le.trans htb2'.2
  rw [hu]
  rw [hHalfT, hHalfU]
  refine (covariantJetNormSq_operatorFieldComposition_sub_le hCa1 hCa1 happ1 happ1
      htrd2 hS2T1 htrU2 hd2).trans ?_
  calc
    2 * (Ca1 * (Ct2 ^ 2 * u) * (S2b R * (pl2 * pl2)) +
        Ca1 * Bt2 ^ 2 *
          (2 * (K2 R * ((pl2 * pl2) * u) +
            K23 R * ((pl2 * pl2) * u)))) =
        2 * (K1 R * ((pl2 * pl2) * u) +
          K12 R * ((pl2 * pl2) * u)) := by
      simp only [K1, K12]
      exact amix_pair_factor_two_lip Ca1 Ct2 (S2b R) Bt2
        (K2 R) (K23 R) pl2 u
    _ = B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
      simp only [B, hpl2, hu]
      exact amix_factorization_lip (K1 R) (K12 R) (1 + A + A ^ 2) D2 N
  exact le_rfl

private theorem amix_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g).HasFirstOrderDifferenceBound :=
  RicciDeTurckLowOrder.mixedConnectionAlongPath_bound g (amixHalf_pair_h1 hDim g)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem inputSymm_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ C : SmoothCcTensor g 2 2,
        covariantJetNormSq (I := I) (M := M) g 1
            (ccInputSlotSymm (I := I) (M := M) g C) ≤
          K * covariantJetNormSq (I := I) (M := M) g 1 C := by
  obtain ⟨Ca, hCa, _, happ⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 2 2 (Or.inl rfl)
  have hKs : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (ccSlotSwapField (I := I) (M := M) g) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  refine ⟨2 * (1 + Ca * covariantJetNormSq (I := I) (M := M) g 2
    (ccSlotSwapField (I := I) (M := M) g)), by positivity, ?_⟩
  intro C
  have hC0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 C :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g C
  have happ' :
      covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2
            (ccSlotSwapField (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 1 C := by
    have h := happ C (ccSlotSwapField (I := I) (M := M) g)
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 1 C *
            covariantJetNormSq (I := I) (M := M) g 2
              (ccSlotSwapField (I := I) (M := M) g) := h
      _ = Ca * covariantJetNormSq (I := I) (M := M) g 2
            (ccSlotSwapField (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 1 C := by ring
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 1
          (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        2 * (1 + Ca * covariantJetNormSq (I := I) (M := M) g 2
            (ccSlotSwapField (I := I) (M := M) g)) *
          covariantJetNormSq (I := I) (M := M) g 1 C := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 1 C _).trans ?_
    linarith [happ']
  have hnn : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1
      (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccSlotSwapField (I := I) (M := M) g)) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hform : ccInputSlotSymm (I := I) (M := M) g C =
      (1 / 2 : ℝ) • (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccSlotSwapField (I := I) (M := M) g)) := rfl
  rw [hform, covariantJetNormSq_smul]
  linarith [hsum, hnn]

private theorem dagLow_bdd_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gm) ≤
        K * (1 + A ^ 2) := by
  obtain ⟨K, hK, hdag⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδP A hA hP3
  refine (hdag gm P hP htie hδ_le hδ0 hδP).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hK

private theorem dagLow_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ^ 2 := by
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 3 4 4 (Or.inl rfl)
  obtain ⟨ρc, Cc, _, hρc, hCc, _, hcl, _⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  have hKp0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  refine ⟨ρc, Ca * covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) * Cc ^ 2,
    hρc, by positivity, ?_⟩
  intro T U gT gU hTtie hUtie hTn hUn
  have hformT : RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT =
      ccOperatorFieldComp (I := I) (M := M) g 3 4 4
        (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation)
        (covGrad (I := I) (M := M) g 3 3
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)) := rfl
  have hformU : RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU =
      ccOperatorFieldComp (I := I) (M := M) g 3 4 4
        (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation)
        (covGrad (I := I) (M := M) g 3 3
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) := rfl
  have hsub :
      RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
          RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation)
          (covGrad (I := I) (M := M) g 3 3
            (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) := by
    rw [hformT, hformU, covGrad_sub, operatorFieldComposition_sub_right]
  have hg : covariantJetNormSq (I := I) (M := M) g 1
      (covGrad (I := I) (M := M) g 3 3
        (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
          RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) ≤
      (Cc * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 :=
    (covariantJetNormSq_covGrad_le g 1 _).trans
      (hcl T U gT gU hTtie hUtie hTn hUn)
  rw [hsub]
  refine (happ _ _).trans ?_
  calc
    Ca * covariantJetNormSq (I := I) (M := M) g 2
          (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) *
        covariantJetNormSq (I := I) (M := M) g 1
          (covGrad (I := I) (M := M) g 3 3
            (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2
            (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) *
          (Cc * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg hCa hKp0)
    _ = Ca * covariantJetNormSq (I := I) (M := M) g 2
          (permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) * Cc ^ 2 *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ^ 2 := by ring

private theorem exists_ricciQuadraticKernel_firstOrder_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (ricciConnectionDifferenceQuadraticKernel g gT -
            ricciConnectionDifferenceQuadraticKernel g gU) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * D2 ^ 2) := by
  obtain ⟨C, hC, hker⟩ :=
    exists_ricciQuadraticKernel_difference_bound hDim g (k := 1) (Or.inl rfl)
  obtain ⟨B, hB, hsec⟩ :=
    exists_connectionDifferenceSection_jet_two_bound hDim g (δ₀ := 1 / 3)
      (by norm_num) (by norm_num)
  obtain ⟨B₀, B₁, hB₀, hB₁, hpair⟩ :=
    connSec_pair_h1 hDim g (δ₀ := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨fun R => (C * B R * (B₀ R + B₁ R)) ^ 2, fun _ _ => sq_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R A D2 hR hA hD2 hT2 hU2 hT3 hU3 hTU2
  let X := 1 + A + A ^ 2
  have hAX : A ≤ X := by unfold X; nlinarith
  have hX := hA.trans hAX
  have hTX := hT3.trans (pow_le_pow_left₀ hA hAX 2)
  have hUX := hU3.trans (pow_le_pow_left₀ hA hAX 2)
  have ht := hsec gT T hT hTtie hδ_le hδ0 hδT R X hR hX hT2 hTX
  have hu := hsec gU U hU hUtie hδ_le hδ0 hδU R X hR hX hU2 hUX
  have hdiff := hpair gT gU T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδ_le hδ0 hδU R A D2 hR hA hD2 hU2 hT3 hTU2
  have h₀ := hB₀ R hR
  have h₁ := hB₁ R hR
  have hlin : B₀ R * D2 + B₁ R * A * D2 ≤ (B₀ R + B₁ R) * X * D2 := by
    rw [← add_mul, add_mul (B₀ R) (B₁ R) X]
    exact mul_le_mul_of_nonneg_right (add_le_add
      (le_mul_of_one_le_right h₀ (by unfold X; nlinarith))
      (mul_le_mul_of_nonneg_left hAX h₁)) hD2
  refine (hker gT gU (B R * X) ((B₀ R + B₁ R) * X * D2) ht hu
    (hdiff.trans (pow_le_pow_left₀ (by positivity) hlin 2))).trans_eq ?_
  dsimp only [X]
  ring

private theorem ricciConnectionDifferenceQuadratic_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 N : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 1
          (ricciConnectionDifferenceQuadraticTerm g gT -
            ricciConnectionDifferenceQuadraticTerm g gU) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 4 2 (Or.inl rfl)
  obtain ⟨ρt, Cft, Bft, hρt, hCft, hBft, hft⟩ := ricciFourTrace_h2_bounds hDim g
  obtain ⟨B, _, hkerb⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound hDim g
  let Bk (R : ℝ) := B R ^ 2
  have hBk : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bk R := fun _ _ => sq_nonneg _
  obtain ⟨Bd, hBd, hkerd⟩ := exists_ricciQuadraticKernel_firstOrder_difference_bound (I := I) (M := M) hDim g
  let K1 : ℝ → ℝ := fun R => Ca * (Cft ^ 2) * Bk R
  let K2 : ℝ → ℝ := fun R => Ca * (Bft ^ 2) * Bd R
  let B : ℝ → ℝ := fun R => 2 * (K1 R + K2 R)
  have hK10 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := by
    intro R hR
    have := hBk R hR
    simp only [K1]
    positivity
  have hK20 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := by
    intro R hR
    have := hBd R hR
    simp only [K2]
    positivity
  refine ⟨ρt, B, hρt, ?_, ?_⟩
  · intro R hR
    have e1 := hK10 R hR
    have e2 := hK20 R hR
    simp only [B]
    linarith
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn
  set W : ℝ := (1 + A + A ^ 2) ^ 4 with hW
  set u : ℝ := D2 ^ 2 + N ^ 2 with hu
  have hu0 : (0 : ℝ) ≤ u := by rw [hu]; positivity
  have hW0 : (0 : ℝ) ≤ W := by rw [hW]; positivity
  have hNu : N ^ 2 ≤ u := by rw [hu]; nlinarith only [sq_nonneg D2]
  have hDu : D2 ^ 2 ≤ u := by rw [hu]; nlinarith only [sq_nonneg N]
  have hftd : covariantJetNormSq (I := I) (M := M) g 2
      (ricciCometricFourTraceCastG0 (I := I) g gT -
        ricciCometricFourTraceCastG0 (I := I) g gU) ≤
      Cft ^ 2 * u := by
    refine (hft.sub_le T U gT gU hTtie hUtie hTn hUn).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hTUn 2).trans hNu) (sq_nonneg _)
  have hftbU := hft.le U gU hUtie hUn
  have hkT2 : covariantJetNormSq (I := I) (M := M) g 2
      (ricciConnectionDifferenceQuadraticKernel g gT) ≤ Bk R * W := by
    rw [hW]
    refine (hkerb gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) 4)
      (sq_nonneg _)
  have hkT1 : covariantJetNormSq (I := I) (M := M) g 1
      (ricciConnectionDifferenceQuadraticKernel g gT) ≤ Bk R * W :=
    le_trans (covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (1:ℕ) ≤ 2) _)
      hkT2
  have hkd : covariantJetNormSq (I := I) (M := M) g 1
      (ricciConnectionDifferenceQuadraticKernel g gT -
        ricciConnectionDifferenceQuadraticKernel g gU) ≤ Bd R * (W * u) := by
    refine (hkerd gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
      R A D2 hR hA hD2 hT2 hU2 hT3 hU3 hTU2).trans ?_
    rw [hW]
    have hBdR := hBd R hR
    have hstep : (1 + A + A ^ 2) ^ 4 * D2 ^ 2 ≤ (1 + A + A ^ 2) ^ 4 * u :=
      mul_le_mul_of_nonneg_left hDu (by positivity)
    exact mul_le_mul_of_nonneg_left hstep hBdR
  have hformT : ricciConnectionDifferenceQuadraticTerm g gT =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g gT)
        (ricciConnectionDifferenceQuadraticKernel g gT) := rfl
  have hformU : ricciConnectionDifferenceQuadraticTerm g gU =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g gU)
        (ricciConnectionDifferenceQuadraticKernel g gU) := rfl
  have hdel : ricciConnectionDifferenceQuadraticTerm g gT -
        ricciConnectionDifferenceQuadraticTerm g gU =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
          (ricciCometricFourTraceCastG0 (I := I) g gT -
            ricciCometricFourTraceCastG0 (I := I) g gU)
          (ricciConnectionDifferenceQuadraticKernel g gT) +
        ccOperatorFieldComp (I := I) (M := M) g 2 4 2
          (ricciCometricFourTraceCastG0 (I := I) g gU)
          (ricciConnectionDifferenceQuadraticKernel g gT -
            ricciConnectionDifferenceQuadraticKernel g gU) := by
    rw [hformT, hformU, operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
    module
  rw [hdel]
  have h1 : covariantJetNormSq (I := I) (M := M) g 1
      (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g gT -
          ricciCometricFourTraceCastG0 (I := I) g gU)
        (ricciConnectionDifferenceQuadraticKernel g gT)) ≤ K1 R * (W * u) := by
    refine (happ _ _).trans ?_
    calc
      Ca * covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCastG0 (I := I) g gT -
              ricciCometricFourTraceCastG0 (I := I) g gU) *
          covariantJetNormSq (I := I) (M := M) g 1
            (ricciConnectionDifferenceQuadraticKernel g gT) ≤
          Ca * (Cft ^ 2 * u) * (Bk R * W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hftd hCa) hkT1
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCa (by positivity))
      _ = K1 R * (W * u) := by simp only [K1]; ring
  have h2 : covariantJetNormSq (I := I) (M := M) g 1
      (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g gU)
        (ricciConnectionDifferenceQuadraticKernel g gT -
          ricciConnectionDifferenceQuadraticKernel g gU)) ≤ K2 R * (W * u) := by
    refine (happ _ _).trans ?_
    calc
      Ca * covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCastG0 (I := I) g gU) *
          covariantJetNormSq (I := I) (M := M) g 1
            (ricciConnectionDifferenceQuadraticKernel g gT -
              ricciConnectionDifferenceQuadraticKernel g gU) ≤
          Ca * (Bft ^ 2) * (Bd R * (W * u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hftbU hCa) hkd
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCa (by positivity))
      _ = K2 R * (W * u) := by simp only [K2]; ring
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans ?_
  have hsum : 2 * (K1 R * (W * u) + K2 R * (W * u)) =
      B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
    simp only [B, hW, hu]
    ring
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
            (ricciCometricFourTraceCastG0 (I := I) g gT -
              ricciCometricFourTraceCastG0 (I := I) g gU)
            (ricciConnectionDifferenceQuadraticKernel g gT)) +
        covariantJetNormSq (I := I) (M := M) g 1
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
            (ricciCometricFourTraceCastG0 (I := I) g gU)
            (ricciConnectionDifferenceQuadraticKernel g gT -
              ricciConnectionDifferenceQuadraticKernel g gU))) ≤
        2 * (K1 R * (W * u) + K2 R * (W * u)) := by linarith [h1, h2]
    _ = B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := hsum

private theorem ricciCovariantDerivativeConnectionDifference_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (P Q : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hQ : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g Q x u v =
            ccTensorBilin (I := I) g Q x v u)
        (_hPtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (_hQtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδQ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g Q) δ)
        (R A D2 N : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 1
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU Q) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
  obtain ⟨Kdag, hKdag, hdagb⟩ := dagLow_bdd_h2 (I := I) (M := M) hDim g
  obtain ⟨ρd, Cd, hρd, hCd, hdagd⟩ := dagLow_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨Cf034, hCf034, h034a, h034f⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 3 4 (Or.inl rfl)
  obtain ⟨Cb034, hCb034, h034b⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Kr1, hKr1, hrf1⟩ := exists_decompositionKernelContractionMonomialField_covariantJetNormSq_le g g 1
  obtain ⟨Kr2, hKr2, hrf2⟩ := exists_decompositionKernelContractionMonomialField_covariantJetNormSq_le g g 2
  obtain ⟨Cf222, hCf222, h222a, h222f⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 2 2 (Or.inl rfl)
  obtain ⟨Be, hBe, hfsb⟩ :=
    RicciDeTurckLowOrder.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Be0, Be1, hBe0, hBe1, hfsd⟩ :=
    RicciDeTurckLowOrder.fullSlot_pair_h1 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let c1 : ℝ := 2 * (Cf034 * Cd + 2 * (Cf034 * Kdag))
  let c2 : ℝ := 2 * (Cb034 * Kdag)
  let D1 : ℝ → ℝ := fun R => Cf222 * Kr1 * c1 * Be R ^ 2
  let D2c : ℝ → ℝ := fun R =>
    Cf222 * Kr2 * c2 * (2 * Be0 R ^ 2 + 2 * Be1 R ^ 2)
  let B : ℝ → ℝ := fun R => 8 * (D1 R + D2c R)
  have hc10 : (0 : ℝ) ≤ c1 := by
    have e1 := mul_nonneg hCf034 hCd
    have e2 := mul_nonneg hCf034 hKdag
    simp only [c1]
    linarith only [e1, e2]
  have hc20 : (0 : ℝ) ≤ c2 := by
    have e1 := mul_nonneg hCb034 hKdag
    simp only [c2]
    linarith only [e1]
  have hD10 : ∀ R : ℝ, 0 ≤ D1 R := by
    intro R
    simp only [D1]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCf222 hKr1) hc10) (sq_nonneg _)
  have hD2c0 : ∀ R : ℝ, 0 ≤ D2c R := by
    intro R
    simp only [D2c]
    refine mul_nonneg (mul_nonneg (mul_nonneg hCf222 hKr2) hc20) ?_
    positivity
  refine ⟨ρd, B, hρd, ?_, ?_⟩
  · intro R hR
    have e1 := hD10 R
    have e2 := hD2c0 R
    simp only [B]
    linarith only [e1, e2]
  intro gT gU P Q hP hQ hPtie hQtie δ hδ_le hδ0 hδP hδQ
    R A D2 N hR hA hD2 hN hP2 hQ2 hP3 hQ3 hPQ2 hPn hQn hPQn
  set p : ℝ := 1 + A + A ^ 2 with hp
  have hp1 : (1 : ℝ) ≤ p := by
    rw [hp]; linarith only [hA, sq_nonneg A]
  have hp0 : (0 : ℝ) ≤ p := by linarith only [hp1]
  have hpA2 : A ^ 2 ≤ p := by
    rw [hp]; linarith only [hA]
  have hpm1 : (0 : ℝ) ≤ p - 1 := by linarith only [hp1]
  have hpq : (0 : ℝ) ≤ p ^ 2 + p + 1 := by
    linarith only [sq_nonneg p, hp0]
  have hp4_1 : p ≤ p ^ 4 := by
    linarith only [mul_nonneg (mul_nonneg hp0 hpm1) hpq]
  have hp4_3 : p ^ 3 ≤ p ^ 4 := by
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hp0 hp0) hp0) hpm1]
  set u : ℝ := D2 ^ 2 + N ^ 2 with hu
  have hu0 : (0 : ℝ) ≤ u := by
    rw [hu]; linarith only [sq_nonneg D2, sq_nonneg N]
  have hNu : N ^ 2 ≤ u := by rw [hu]; linarith only [sq_nonneg D2]
  have hDu : D2 ^ 2 ≤ u := by rw [hu]; linarith only [sq_nonneg N]
  have hpu0 : (0 : ℝ) ≤ p * u := mul_nonneg hp0 hu0
  have hpu : p * u ≤ p ^ 4 * u := mul_le_mul_of_nonneg_right hp4_1 hu0
  have hp3u : p ^ 3 * u ≤ p ^ 4 * u := mul_le_mul_of_nonneg_right hp4_3 hu0
  have huple : u ≤ p * u := by
    have h := mul_le_mul_of_nonneg_right hp1 hu0
    linarith only [h]
  set GT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT)
      (covGrad (I := I) (M := M) g 0 2 P) with hGT
  set GU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
      (covGrad (I := I) (M := M) g 0 2 Q) with hGU
  set ET : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT) with hET
  set EU : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU) with hEU
  have hdagU : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
      Kdag * (1 + A ^ 2) :=
    hdagb gU Q hQ hQtie hδ_le hδ0 hδQ A hA hQ3
  have hdagd' : covariantJetNormSq (I := I) (M := M) g 1
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
        RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤ Cd * N ^ 2 := by
    refine (hdagd P Q gT gU hPtie hQtie hPn hQn).trans ?_
    have hsq : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ^ 2 ≤
        N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPQn 2
    exact mul_le_mul_of_nonneg_left hsq hCd
  have hgP2 : covariantJetNormSq (I := I) (M := M) g 2
      (covGrad (I := I) (M := M) g 0 2 P) ≤ A ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g P).trans hP3
  have hgQ2 : covariantJetNormSq (I := I) (M := M) g 2
      (covGrad (I := I) (M := M) g 0 2 Q) ≤ A ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g Q).trans hQ3
  have hgd1 : covariantJetNormSq (I := I) (M := M) g 1
      (covGrad (I := I) (M := M) g 0 2 (P - Q)) ≤ D2 ^ 2 :=
    (covariantJetNormSq_covGrad_le g 1 (P - Q)).trans hPQ2
  have hGcomb : ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
          RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
        (covGrad (I := I) (M := M) g 0 2 P) +
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
        (covGrad (I := I) (M := M) g 0 2 (P - Q)) = GT - GU := by
    rw [hGT, hGU, operatorFieldComposition_sub_left, covGrad_sub, operatorFieldComposition_sub_right]
    module
  have hGd : covariantJetNormSq (I := I) (M := M) g 1 (GT - GU) ≤ c1 * (p * u) := by
    rw [← hGcomb]
    have e1 : covariantJetNormSq (I := I) (M := M) g 1
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 P)) ≤
        Cf034 * Cd * (p * u) := by
      refine (h034f _ _).trans ?_
      have hstep : Cf034 * covariantJetNormSq (I := I) (M := M) g 1
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
          covariantJetNormSq (I := I) (M := M) g 2
            (covGrad (I := I) (M := M) g 0 2 P) ≤
          Cf034 * (Cd * N ^ 2) * A ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdagd' hCf034) hgP2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCf034 (mul_nonneg hCd (sq_nonneg N)))
      refine hstep.trans ?_
      have hNA : N ^ 2 * A ^ 2 ≤ u * p :=
        mul_le_mul hNu hpA2 (sq_nonneg A) hu0
      have hmulc : Cf034 * Cd * (N ^ 2 * A ^ 2) ≤ Cf034 * Cd * (u * p) :=
        mul_le_mul_of_nonneg_left hNA (mul_nonneg hCf034 hCd)
      calc
        Cf034 * (Cd * N ^ 2) * A ^ 2 =
            Cf034 * Cd * (N ^ 2 * A ^ 2) := by ring
        _ ≤ Cf034 * Cd * (u * p) := hmulc
        _ = Cf034 * Cd * (p * u) := by ring
    have e2 : covariantJetNormSq (I := I) (M := M) g 1
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (covGrad (I := I) (M := M) g 0 2 (P - Q))) ≤
        2 * (Cf034 * Kdag) * (p * u) := by
      refine (h034a _ _).trans ?_
      have hstep : Cf034 * covariantJetNormSq (I := I) (M := M) g 2
            (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
          covariantJetNormSq (I := I) (M := M) g 1
            (covGrad (I := I) (M := M) g 0 2 (P - Q)) ≤
          Cf034 * (Kdag * (1 + A ^ 2)) * D2 ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdagU hCf034) hgd1
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCf034 (mul_nonneg hKdag (by positivity)))
      refine hstep.trans ?_
      have h1 : (1 : ℝ) + A ^ 2 ≤ 2 * p := by linarith only [hp1, hpA2]
      have h2 : (1 + A ^ 2) * D2 ^ 2 ≤ 2 * p * D2 ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg D2)
      have h3 : 2 * p * D2 ^ 2 ≤ 2 * p * u :=
        mul_le_mul_of_nonneg_left hDu (by linarith only [hp0])
      have hAD : (1 + A ^ 2) * D2 ^ 2 ≤ 2 * (p * u) := by
        linarith only [h2, h3]
      have hmulc : Cf034 * Kdag * ((1 + A ^ 2) * D2 ^ 2) ≤
          Cf034 * Kdag * (2 * (p * u)) :=
        mul_le_mul_of_nonneg_left hAD (mul_nonneg hCf034 hKdag)
      calc
        Cf034 * (Kdag * (1 + A ^ 2)) * D2 ^ 2 =
            Cf034 * Kdag * ((1 + A ^ 2) * D2 ^ 2) := by ring
        _ ≤ Cf034 * Kdag * (2 * (p * u)) := hmulc
        _ = 2 * (Cf034 * Kdag) * (p * u) := by ring
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans ?_
    simp only [c1]
    linarith only [e1, e2]
  have hGU2 : covariantJetNormSq (I := I) (M := M) g 2 GU ≤ c2 * p ^ 2 := by
    rw [hGU]
    refine (h034b _ _).trans ?_
    have hstep : Cb034 * covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 Q) ≤
        Cb034 * (Kdag * (1 + A ^ 2)) * A ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdagU hCb034) hgQ2
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCb034 (mul_nonneg hKdag (by positivity)))
    refine hstep.trans ?_
    have h1 : (1 : ℝ) + A ^ 2 ≤ 2 * p := by linarith only [hp1, hpA2]
    have h2 : (1 + A ^ 2) * A ^ 2 ≤ 2 * p * A ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg A)
    have h3 : 2 * p * A ^ 2 ≤ 2 * p * p :=
      mul_le_mul_of_nonneg_left hpA2 (by linarith only [hp0])
    have hAA : (1 + A ^ 2) * A ^ 2 ≤ 2 * p ^ 2 := by
      linarith only [h2, h3]
    have hmulc : Cb034 * Kdag * ((1 + A ^ 2) * A ^ 2) ≤
        Cb034 * Kdag * (2 * p ^ 2) :=
      mul_le_mul_of_nonneg_left hAA (mul_nonneg hCb034 hKdag)
    simp only [c2]
    calc
      Cb034 * (Kdag * (1 + A ^ 2)) * A ^ 2 =
          Cb034 * Kdag * ((1 + A ^ 2) * A ^ 2) := by ring
      _ ≤ Cb034 * Kdag * (2 * p ^ 2) := hmulc
      _ = 2 * (Cb034 * Kdag) * p ^ 2 := by ring
  have hETb : covariantJetNormSq (I := I) (M := M) g 2 ET ≤ Be R ^ 2 := by
    rw [hET]
    exact hfsb gT P hP hPtie hδ_le hδ0 hδP R hR hP2
  have hEd : covariantJetNormSq (I := I) (M := M) g 1 (ET - EU) ≤
      (2 * Be0 R ^ 2 + 2 * Be1 R ^ 2) * (p * u) := by
    rw [hET, hEU]
    refine (hfsd gT gU P Q hP hQ hPtie hQtie hδ_le hδ0 hδP hδ_le hδ0 hδQ
      R A D2 hR hA hD2 hQ2 hP3 hPQ2).trans ?_
    have hstep : (Be0 R * D2 + Be1 R * A * D2) ^ 2 ≤
        2 * Be0 R ^ 2 * D2 ^ 2 + 2 * Be1 R ^ 2 * (A ^ 2 * D2 ^ 2) := by
      linarith only [sq_nonneg (Be0 R * D2 - Be1 R * A * D2)]
    refine hstep.trans ?_
    have e1 : D2 ^ 2 ≤ p * u := by linarith only [hDu, huple]
    have e2 : A ^ 2 * D2 ^ 2 ≤ p * u :=
      mul_le_mul hpA2 hDu (sq_nonneg D2) hp0
    have f1 : 2 * Be0 R ^ 2 * D2 ^ 2 ≤ 2 * Be0 R ^ 2 * (p * u) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have f2 : 2 * Be1 R ^ 2 * (A ^ 2 * D2 ^ 2) ≤
        2 * Be1 R ^ 2 * (p * u) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith only [f1, f2]
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 1
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ) ≤
        2 * (D1 R * (p * u) + D2c R * (p ^ 3 * u)) := by
    intro σ
    have hfT : RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ =
        ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g GT σ)
          ET := by rw [hET]; rfl
    have hfU : RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
        ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g GU σ)
          EU := by rw [hEU]; rfl
    have hsub : RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
        ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField (I := I) (M := M) g g
              (GT - GU) σ) ET +
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (decompositionKernelContractionMonomialField (I := I) (M := M) g g GU σ)
            (ET - EU) := by
      rw [hfT, hfU, kernelContractionMonomialField_sub, operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
      module
    rw [hsub]
    have e1 : covariantJetNormSq (I := I) (M := M) g 1
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g
            (GT - GU) σ) ET) ≤ D1 R * (p * u) := by
      refine (h222f _ _).trans ?_
      have hr : covariantJetNormSq (I := I) (M := M) g 1
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g
            (GT - GU) σ) ≤ Kr1 * (c1 * (p * u)) :=
        (hrf1 (GT - GU) σ).trans (mul_le_mul_of_nonneg_left hGd hKr1)
      have hstep : Cf222 * covariantJetNormSq (I := I) (M := M) g 1
            (decompositionKernelContractionMonomialField (I := I) (M := M) g g
              (GT - GU) σ) *
          covariantJetNormSq (I := I) (M := M) g 2 ET ≤
          Cf222 * (Kr1 * (c1 * (p * u))) * Be R ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr hCf222) hETb
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCf222 (mul_nonneg hKr1 (mul_nonneg hc10 hpu0)))
      refine hstep.trans ?_
      simp only [D1]
      apply le_of_eq
      ring
    have e2 : covariantJetNormSq (I := I) (M := M) g 1
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g GU σ)
          (ET - EU)) ≤ D2c R * (p ^ 3 * u) := by
      refine (h222a _ _).trans ?_
      have hr : covariantJetNormSq (I := I) (M := M) g 2
          (decompositionKernelContractionMonomialField (I := I) (M := M) g g GU σ) ≤
          Kr2 * (c2 * p ^ 2) :=
        (hrf2 GU σ).trans (mul_le_mul_of_nonneg_left hGU2 hKr2)
      have hstep : Cf222 * covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField (I := I) (M := M) g g
              GU σ) *
          covariantJetNormSq (I := I) (M := M) g 1 (ET - EU) ≤
          Cf222 * (Kr2 * (c2 * p ^ 2)) *
            ((2 * Be0 R ^ 2 + 2 * Be1 R ^ 2) * (p * u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr hCf222) hEd
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCf222
            (mul_nonneg hKr2 (mul_nonneg hc20 (sq_nonneg p))))
      refine hstep.trans ?_
      simp only [D2c]
      apply le_of_eq
      ring
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans ?_
    linarith only [e1, e2]
  have hDAT : RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT P =
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rw [hGT]; rfl
  have hDAU : RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU Q =
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
        RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rw [hGU]; rfl
  have hsplit : RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT P -
        RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU Q =
      (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) -
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) := by
    rw [hDAT, hDAU]
    abel
  rw [hsplit]
  refine (covariantJetNormSq_sub_le (I := I) (M := M) g 1 _ _).trans ?_
  have hA' := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
  have hB' := hmono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
  have hfold : D1 R * (p * u) + D2c R * (p ^ 3 * u) ≤
      (D1 R + D2c R) * (p ^ 4 * u) := by
    have e1 : D1 R * (p * u) ≤ D1 R * (p ^ 4 * u) :=
      mul_le_mul_of_nonneg_left hpu (hD10 R)
    have e2 : D2c R * (p ^ 3 * u) ≤ D2c R * (p ^ 4 * u) :=
      mul_le_mul_of_nonneg_left hp3u (hD2c0 R)
    have e3 : (D1 R + D2c R) * (p ^ 4 * u) =
        D1 R * (p ^ 4 * u) + D2c R * (p ^ 4 * u) := by ring
    rw [e3]
    exact add_le_add e1 e2
  have hlast : (8 : ℝ) * ((D1 R + D2c R) * (p ^ 4 * u)) =
      B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
    simp only [B, hp, hu]
    ring
  refine le_trans ?_ (le_of_eq hlast)
  linarith only [hA', hB', hfold]

private theorem good_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 N : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 1
          (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
            RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
  obtain ⟨Ks, hKs, hsymm⟩ := inputSymm_h1 (I := I) (M := M) hDim g
  obtain ⟨ρA, BA, hρA, hBA, haa⟩ := ricciConnectionDifferenceQuadratic_pairing_firstOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρD, BD, hρD, hBD, hda⟩ := ricciCovariantDerivativeConnectionDifference_pairing_firstOrder_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => Ks * (2 * (BA R + BD R))
  refine ⟨min ρA ρD, B, lt_min hρA hρD, ?_, ?_⟩
  · intro R hR
    have e1 := hBA R hR
    have e2 := hBD R hR
    simp only [B]
    positivity
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  obtain ⟨hQsymm, hQtie, hδQ, hQ2, hQ3, hQn⟩ :=
    MetricPathCoefficient.radial_bounds g U hU hδ_lt hδU hδZ hU2 hU3 hUn hs
  obtain ⟨hPQ2, hPQn⟩ := MetricPathCoefficient.radial_sub_bounds hs hTU2 hTUn
  have hPnA := hPn.trans (min_le_left _ _)
  have hQnA := hQn.trans (min_le_left _ _)
  have hPnD := hPn.trans (min_le_right _ _)
  have hQnD := hQn.trans (min_le_right _ _)
  set Z : ℝ := (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) with hZ
  have hAA : covariantJetNormSq (I := I) (M := M) g 1
      (ricciConnectionDifferenceQuadraticTerm g gmT -
        ricciConnectionDifferenceQuadraticTerm g gmU) ≤ BA R * Z := by
    rw [hZ]
    exact haa gmT gmU P Q hPsymm hQsymm hPtie hQtie hδ_le hδ0 hδP hδQ hδZ
      R A D2 N hR hA hD2 hN hP2 hQ2 hP3 hQ3 hPQ2 hPnA hQnA hPQn
  have hDA : covariantJetNormSq (I := I) (M := M) g 1
      (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
        RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) ≤
      BD R * Z := by
    rw [hZ]
    exact hda gmT gmU P Q hPsymm hQsymm hPtie hQtie hδ_le hδ0 hδP hδQ
      R A D2 N hR hA hD2 hN hP2 hQ2 hP3 hQ3 hPQ2 hPnD hQnD hPQn
  have hlowT : RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
      ricciConnectionDifferenceQuadraticTerm g gmT +
        RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P := rfl
  have hlowU : RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
      ricciConnectionDifferenceQuadraticTerm g gmU +
        RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q := rfl
  have hgoodT : RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
      ccInputSlotSymm (I := I) (M := M) g
        (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P) := rfl
  have hgoodU : RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
      ccInputSlotSymm (I := I) (M := M) g
        (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q) := rfl
  have hlow : RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
        RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
      (ricciConnectionDifferenceQuadraticTerm g gmT -
          ricciConnectionDifferenceQuadraticTerm g gmU) +
        (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
          RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) := by
    rw [hlowT, hlowU]
    abel
  have hgood : RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
        RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
      ccInputSlotSymm (I := I) (M := M) g
        ((ricciConnectionDifferenceQuadraticTerm g gmT -
            ricciConnectionDifferenceQuadraticTerm g gmU) +
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := by
    rw [hgoodT, hgoodU, ccInputSlotSymm_sub, hlow]
  rw [hgood]
  have hZ0 : (0 : ℝ) ≤ Z := by rw [hZ]; positivity
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm g gmT -
              ricciConnectionDifferenceQuadraticTerm g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) ≤
        Ks * covariantJetNormSq (I := I) (M := M) g 1
          ((ricciConnectionDifferenceQuadraticTerm g gmT -
              ricciConnectionDifferenceQuadraticTerm g gmU) +
            (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) :=
      hsymm _
    _ ≤ Ks * (2 * (covariantJetNormSq (I := I) (M := M) g 1
          (ricciConnectionDifferenceQuadraticTerm g gmT -
            ricciConnectionDifferenceQuadraticTerm g gmU) +
        covariantJetNormSq (I := I) (M := M) g 1
          (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) :=
      mul_le_mul_of_nonneg_left (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _) hKs
    _ ≤ Ks * (2 * (BA R * Z + BD R * Z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num)) hKs
    _ = B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
      simp only [B, hZ]
      ring

omit [SigmaCompactSpace M] in
theorem RicciDeTurckPairing.lowerScalePathIntegrand_sub_decomposition
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδT hδZ s -
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g U hδU hδZ s =
      (((((-2 : ℝ) •
            (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
              RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) +
          ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
              lieDecompositionQ lieDecompositionEps s) -
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
              lieDecompositionQ lieDecompositionEps s))) +
        (lieCorrectionZeroVectorBundle (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
          lieCorrectionZeroVectorBundle (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s))) +
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g)) +
        (lieCorrectionZeroRiemann (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
          lieCorrectionZeroRiemann (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s))) := by
  rw [RicciDeTurckPairing.lowerScalePathIntegrand_decomposition (I := I) (M := M) g T hT hδ_lt hδT hδZ hs,
    RicciDeTurckPairing.lowerScalePathIntegrand_decomposition (I := I) (M := M) g U hU hδ_lt hδU hδZ hs]
  dsimp only
  module

private theorem selfLow_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 N : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 1
          (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g T hδT hδZ s -
            RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g U hδU hδZ s) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
  obtain ⟨ρg, Background, hρg, hBackground, hgood⟩ :=
    good_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨ρl, Bl, hρl, hBl, hlie⟩ :=
    RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_bound
      (weight := fun A => (1 + A + A ^ 2) ^ 4) hDim g (Or.inl rfl)
      (fun A hA => pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) _)
  obtain ⟨ρv, Bv, hρv, hBv, hvb⟩ :=
    vb_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨ρa, Ba, hρa, hBa, hamix⟩ :=
    amix_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨ρr, Cr, hρr, hCr, hriem⟩ :=
    riem_pair_h1 (I := I) (M := M) hDim g
  set ρ : ℝ := min (min ρg ρl) (min ρv (min ρa ρr)) with hρdef
  have hρ0 : 0 < ρ :=
    lt_min (lt_min hρg hρl) (lt_min hρv (lt_min hρa hρr))
  let B : ℝ → ℝ := fun R =>
    64 * Background R + 16 * Bl R + 8 * Bv R + 4 * Ba R + 2 * Cr ^ 2
  refine ⟨ρ, B, hρ0, ?_, ?_⟩
  · intro R hR
    have h1 := hBackground R hR
    have h2 := hBl R hR
    have h3 := hBv R hR
    have h4 := hBa R hR
    have h5 : (0 : ℝ) ≤ Cr ^ 2 := sq_nonneg _
    simp only [B]
    positivity
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hρc : ρ ≤ ρg ∧ ρ ≤ ρl ∧ ρ ≤ ρv ∧ ρ ≤ ρa ∧ ρ ≤ ρr := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hρdef]
        first
        | exact le_trans (min_le_left _ _) (min_le_left _ _)
        | exact le_trans (min_le_left _ _) (min_le_right _ _)
        | exact le_trans (min_le_right _ _) (min_le_left _ _)
        | exact le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_left _ _))
        | exact le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXg := hgood T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans hρc.1) (hUn.trans hρc.1) hTUn hs
  have hXl := hlie T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans hρc.2.1) (hUn.trans hρc.2.1) hTUn hs
  have hXv := hvb T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans hρc.2.2.1) (hUn.trans hρc.2.2.1) hTUn hs
  have hXa := hamix T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans hρc.2.2.2.1) (hUn.trans hρc.2.2.2.1) hTUn hs
  dsimp only [RicciDeTurckLowOrder.mixedConnectionAlongPath,
    RicciDeTurckLowOrder.vectorBundleAlongPath, MetricPathCoefficient.along,
    RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath] at hXa hXv hXl
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hPtie := (MetricPathCoefficient.radial_metric g T hδ_lt hδT hδZ hs).1
  have hQtie := (MetricPathCoefficient.radial_metric g U hδ_lt hδU hδZ hs).1
  have hPn := MetricPathCoefficient.radial_sobolev_le hs (hTn.trans hρc.2.2.2.2)
  have hQn := MetricPathCoefficient.radial_sobolev_le hs (hUn.trans hρc.2.2.2.2)
  have hPQn := MetricPathCoefficient.radial_sub_sobolev_le hs hTUn
  have hpl1 : (1 : ℝ) ≤ (1 + A + A ^ 2) ^ 4 := by
    have hb1 : (1 : ℝ) ≤ 1 + A + A ^ 2 := by
      calc
        (1 : ℝ) ≤ 1 + A := le_add_of_nonneg_right hA
        _ ≤ 1 + A + A ^ 2 := le_add_of_nonneg_right (sq_nonneg A)
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (1 + A + A ^ 2) ^ 4 :=
        pow_le_pow_left₀ zero_le_one hb1 4
  have hXr : covariantJetNormSq (I := I) (M := M) g 1
      (lieCorrectionZeroRiemann (I := I) (M := M) g gmT -
        lieCorrectionZeroRiemann (I := I) (M := M) g gmU) ≤
      Cr ^ 2 * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
    refine (hriem P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
    have h1 : Cr * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖ ≤ Cr * N :=
      mul_le_mul_of_nonneg_left hPQn hCr
    have h2 : (Cr * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - Q)‖) ^ 2 ≤ (Cr * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCr (norm_nonneg _)) h1 2
    refine h2.trans ?_
    have hN2 : (Cr * N) ^ 2 = Cr ^ 2 * N ^ 2 := by ring
    rw [hN2]
    have hstep : N ^ 2 ≤ (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) := by
      calc
        N ^ 2 ≤ D2 ^ 2 + N ^ 2 := le_add_of_nonneg_left (sq_nonneg D2)
        _ = 1 * (D2 ^ 2 + N ^ 2) := (one_mul _).symm
        _ ≤ (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) :=
          mul_le_mul_of_nonneg_right hpl1
            (add_nonneg (sq_nonneg D2) (sq_nonneg N))
    exact mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
  rw [RicciDeTurckPairing.lowerScalePathIntegrand_sub_decomposition (I := I) (M := M) g T U hT hU
    hδ_lt hδT hδU hδZ hs]
  set Y1 : SmoothCcTensor g 2 2 :=
    (-2 : ℝ) •
      (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
        RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q)
    with hY1
  set Y2 : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmT g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
          lieDecompositionQ lieDecompositionEps s) -
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gmU g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
          lieDecompositionQ lieDecompositionEps s) with hY2
  set Y3 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT -
      lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU with hY3
  set Y4 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gmT g -
      lieCorrectionZeroMixedConnection (I := I) (M := M) g gmU g with hY4
  set Y5 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroRiemann (I := I) (M := M) g gmT -
      lieCorrectionZeroRiemann (I := I) (M := M) g gmU with hY5
  set X : ℝ := (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hj1 : covariantJetNormSq (I := I) (M := M) g 1 Y1 ≤ 4 * (Background R * X) := by
    rw [hY1]
    rw [covariantJetNormSq_smul]
    have h4 : ((-2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [h4]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hXg (by norm_num : (0 : ℝ) ≤ 4)
  have hj2 : covariantJetNormSq (I := I) (M := M) g 1 Y2 ≤ Bl R * X := by
    rw [hY2]
    exact hXl
  have hj3 : covariantJetNormSq (I := I) (M := M) g 1 Y3 ≤ Bv R * X := by
    rw [hY3]
    exact hXv
  have hj4 : covariantJetNormSq (I := I) (M := M) g 1 Y4 ≤ Ba R * X := by
    rw [hY4]
    exact hXa
  have hj5 : covariantJetNormSq (I := I) (M := M) g 1 Y5 ≤ Cr ^ 2 * X := by
    rw [hY5]
    exact hXr
  have h12 : covariantJetNormSq (I := I) (M := M) g 1 (Y1 + Y2) ≤
      2 * (4 * (Background R * X) + Bl R * X) := by
    have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 1 Y1 Y2
    exact hadd.trans
      (mul_le_mul_of_nonneg_left (add_le_add hj1 hj2) (by norm_num))
  have h123 : covariantJetNormSq (I := I) (M := M) g 1 ((Y1 + Y2) + Y3) ≤
      2 * (2 * (4 * (Background R * X) + Bl R * X) + Bv R * X) := by
    have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 1 (Y1 + Y2) Y3
    exact hadd.trans
      (mul_le_mul_of_nonneg_left (add_le_add h12 hj3) (by norm_num))
  have h1234 : covariantJetNormSq (I := I) (M := M) g 1 (((Y1 + Y2) + Y3) + Y4) ≤
      2 * (2 * (2 * (4 * (Background R * X) + Bl R * X) + Bv R * X) +
        Ba R * X) := by
    have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 1 ((Y1 + Y2) + Y3) Y4
    exact hadd.trans
      (mul_le_mul_of_nonneg_left (add_le_add h123 hj4) (by norm_num))
  calc
    covariantJetNormSq (I := I) (M := M) g 1 ((((Y1 + Y2) + Y3) + Y4) + Y5) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 1 (((Y1 + Y2) + Y3) + Y4) +
        covariantJetNormSq (I := I) (M := M) g 1 Y5) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _
    _ ≤ 2 * (2 * (2 * (2 * (4 * (Background R * X) + Bl R * X) + Bv R * X) +
        Ba R * X) + Cr ^ 2 * X) := by
      exact mul_le_mul_of_nonneg_left (add_le_add h1234 hj5) (by norm_num)
    _ = B R * X := by
      simp only [B]
      ring

theorem zeroOrderCoefficientDifference_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 N : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 1
          (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
            (lt_of_le_of_lt hδ_le
              (by norm_num : (1 : ℝ) / 3 < 1))
            hδT hδU hδZ) ≤
        B R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
  obtain ⟨ρ, Bs, hρ, hBs, hker⟩ :=
    selfLow_pair_h1 (I := I) (M := M) hDim g
  refine ⟨ρ, Bs, hρ, hBs, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn
  let hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g T hδT hδZ s -
      RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g g U hδU hδZ s
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :=
    JointlySmoothCcTensorFamily.sub g
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g T hδT hδZ)
      (RicciDeTurckLowOrder.selfLow_joint
        (I := I) (M := M) g g U hδU hδZ)
  set X : ℝ := (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    positivity
  set Btot : ℝ := Real.sqrt (Bs R * X) with hBtot
  have hB0 : 0 ≤ Btot := Real.sqrt_nonneg _
  have hBsq : Btot ^ 2 = Bs R * X := by
    rw [hBtot]
    exact Real.sq_sqrt (mul_nonneg (hBs R hR) hX0)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 1 (Φ s) ≤ Btot ^ 2 := by
    intro s hs
    rw [hBsq]
    have := hker T U hT hU hδ_le hδ0 hδT hδU hδZ
      R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2 hTn hUn hTUn hs
    rw [← hXdef] at this
    exact this
  have hpath := pathIntegralCoeffField_jetL2_le
    g 2 2 (Finset.range (1 + 1)) Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := Btot ^ 2)
    (by
      intro t ht
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hpoint t ht)
  have hfin : covariantJetNormSq (I := I) (M := M) g 1
      (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U hδ_lt hδT hδU hδZ) ≤
      Btot ^ 2 := by
    simpa only [covariantJetNormSq, ricciDeTurckLowOrderDifference, Φ, S, Nat.reduceAdd] using hpath
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
          (lt_of_le_of_lt hδ_le
            (by norm_num : (1 : ℝ) / 3 < 1))
          hδT hδU hδZ) ≤ Btot ^ 2 := hfin
    _ = Bs R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) := by
      rw [hBsq, hXdef]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem grad_shift_lip
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 1
        (iteratedCovGrad (I := I) g 0 2 1 W) ≤
      covariantJetNormSq (I := I) (M := M) g 2 W := by
  have hcomp : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g 0 3 i
          (iteratedCovGrad (I := I) g 0 2 1 W)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g 0 2 (1 + i) W‖ ^ 2 := by
    intro i
    rw [SmoothCcTensor.norm_def (I := I) (M := M),
      SmoothCcTensor.norm_def (I := I) (M := M),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 0 (3 + i)
        (iteratedCovGrad (I := I) g 0 3 i
          (iteratedCovGrad (I := I) g 0 2 1 W)),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 0 (2 + (1 + i))
        (iteratedCovGrad (I := I) g 0 2 (1 + i) W)]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun x => ?_))
    exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 2 1 i W x
  have h0 : (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g 0 2 0 W‖ ^ 2 :=
    sq_nonneg _
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (iteratedCovGrad (I := I) g 0 2 1 W) =
      ‖iteratedCovGrad (I := I) g 0 3 0
          (iteratedCovGrad (I := I) g 0 2 1 W)‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g 0 3 1
          (iteratedCovGrad (I := I) g 0 2 1 W)‖ ^ 2 := by
      simp only [covariantJetNormSq, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
    _ = ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g 0 2 2 W‖ ^ 2 := by
      rw [hcomp 0, hcomp 1]
    _ ≤ ‖iteratedCovGrad (I := I) g 0 2 0 W‖ ^ 2 +
        (‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g 0 2 2 W‖ ^ 2) := by
      exact le_add_of_nonneg_left h0
    _ = covariantJetNormSq (I := I) (M := M) g 2 W := by
      simp only [covariantJetNormSq, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      ring

theorem firstOrderCoefficientDifference_lowAction_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ C : ℝ, ∃ Bq : ℝ → ℝ, ∃ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ C ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ Bq R) ∧
      0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ W : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          ((lowerScaleDiff (I := I) (M := M) g T U
              (lt_of_le_of_lt hδ_le
                (by norm_num : (1 : ℝ) / 3 < 1))
              hδT hδU hδZ).firstOrderAction (I := I) (M := M) W)‖ ≤
        C * Real.sqrt
            (Bq R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
              (B0 * D3 + B1 * N + B1 * A * N) ^ 2) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
  obtain ⟨ρ0, Bq0, hρ0, hBq0, hc0⟩ :=
    zeroOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  obtain ⟨ρ1, B0c, B1c, hρ1, hB0c, hB1c, hc1⟩ :=
    firstOrderCoefficientDifference_tame (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, _, happ12⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 2 2 (Or.inl rfl)
  obtain ⟨Cb, hCb, happ21, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 3 2 (Or.inl rfl)
  obtain ⟨Cs, hCs, hspec⟩ :=
    exists_firstOrderAction_secondToFirstOrder_spectralSobolev_bound (I := I) (M := M) g
  set ρ : ℝ := min ρ0 ρ1 with hρdef
  have hρpos : 0 < ρ := lt_min hρ0 hρ1
  set K : ℝ := 2 * Ca + 2 * Cb with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact add_nonneg (mul_nonneg (by norm_num) hCa) (mul_nonneg (by norm_num) hCb)
  let Bq : ℝ → ℝ := fun R => K * Bq0 R
  let B0 : ℝ := Real.sqrt K * B0c
  let B1 : ℝ := Real.sqrt K * B1c
  have hB0' : 0 ≤ B0 := mul_nonneg (Real.sqrt_nonneg _) hB0c
  have hB1' : 0 ≤ B1 := mul_nonneg (Real.sqrt_nonneg _) hB1c
  refine ⟨ρ, Cs, Bq, B0, B1, hρpos, hCs,
    fun R hR => mul_nonneg hK0 (hBq0 R hR), hB0', hB1', ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN hT2 hU2 hT3 hU3 hTU2 hTU3 hTn hUn hTUn W
  have hM0 := hc0 T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D2 N hR hA hD2 hN hT2 hU2 hT3 hU3 hTU2
    (hTn.trans (min_le_left _ _)) (hUn.trans (min_le_left _ _)) hTUn
  have hM1 := hc1 T U hT hU hδ_le hδ0 hδT hδU hδZ
    (hTn.trans (min_le_right _ _)) (hUn.trans (min_le_right _ _))
    A D3 hA hD3 hT3 hTU3
  set X : ℝ := (1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2) with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    positivity
  set Nrm : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    with hNrm
  set M1 : ℝ := (B0c * D3 + B1c * Nrm + B1c * A * Nrm) ^ 2 with hM1def
  have hM1n : 0 ≤ M1 := sq_nonneg _
  set Q : ℝ := K * (Bq0 R * X + M1) with hQdef
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg hK0
      (add_nonneg (mul_nonneg (hBq0 R hR) hX0) hM1n)
  set D : LowerScaleActionCoefficients g :=
    lowerScaleDiff (I := I) (M := M) g T U
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
      hδT hδU hδZ with hDdef
  have hcore : ∀ V : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 1
          (D.firstOrderAction (I := I) (M := M) V) ≤
        Q * covariantJetNormSq (I := I) (M := M) g 2 V := by
    intro V
    have hC0eq : D.zeroOrderCoefficient = ricciDeTurckLowOrderDifference (I := I) (M := M) g T U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
        hδT hδU hδZ := by
      rw [hDdef]
      exact lowerScaleDifference_zeroOrderCoefficient (I := I) (M := M) g T U _ hδT hδU hδZ
    have hC1eq : D.firstOrderCoefficient = firstOrderCoefficientDifference (I := I) (M := M) g T U
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
        hδT hδU hδZ := by
      rw [hDdef]
      exact lowerScaleDifference_firstOrderCoefficient (I := I) (M := M) g T U _ hδT hδU hδZ
    have hj0 : covariantJetNormSq (I := I) (M := M) g 1 D.zeroOrderCoefficient ≤ Bq0 R * X := by
      rw [hC0eq]
      exact hM0
    have hj1 : covariantJetNormSq (I := I) (M := M) g 2 D.firstOrderCoefficient ≤ M1 := by
      rw [hC1eq]
      exact hM1
    have ha1 : D.firstOrderAction (I := I) (M := M) V =
        operatorFieldApply (I := I) (M := M) g 2 2 D.zeroOrderCoefficient V +
          operatorFieldApply (I := I) (M := M) g 3 2 D.firstOrderCoefficient
            (iteratedCovGrad (I := I) g 0 2 1 V) := rfl
    rw [ha1]
    have hL : covariantJetNormSq (I := I) (M := M) g 1
        (operatorFieldApply (I := I) (M := M) g 2 2 D.zeroOrderCoefficient V) ≤
        Ca * (Bq0 R * X) * covariantJetNormSq (I := I) (M := M) g 2 V := by
      have h := happ12 D.zeroOrderCoefficient V
      rw [operatorFieldComposition_zero_eq_operatorFieldApply] at h
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj0 hCa)
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g V)
    have hRt : covariantJetNormSq (I := I) (M := M) g 1
        (operatorFieldApply (I := I) (M := M) g 3 2 D.firstOrderCoefficient
          (iteratedCovGrad (I := I) g 0 2 1 V)) ≤
        Cb * M1 * covariantJetNormSq (I := I) (M := M) g 2 V := by
      have h := happ21 D.firstOrderCoefficient (iteratedCovGrad (I := I) g 0 2 1 V)
      rw [operatorFieldComposition_zero_eq_operatorFieldApply] at h
      refine h.trans
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hj1 hCb)
          (grad_shift_lip (I := I) (M := M) g V)
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _)
          (mul_nonneg hCb hM1n))
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (operatorFieldApply (I := I) (M := M) g 2 2 D.zeroOrderCoefficient V +
            operatorFieldApply (I := I) (M := M) g 3 2 D.firstOrderCoefficient
              (iteratedCovGrad (I := I) g 0 2 1 V)) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 1
            (operatorFieldApply (I := I) (M := M) g 2 2 D.zeroOrderCoefficient V) +
          covariantJetNormSq (I := I) (M := M) g 1
            (operatorFieldApply (I := I) (M := M) g 3 2 D.firstOrderCoefficient
              (iteratedCovGrad (I := I) g 0 2 1 V))) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _
      _ ≤ 2 * (Ca * (Bq0 R * X) * covariantJetNormSq (I := I) (M := M) g 2 V +
          Cb * M1 * covariantJetNormSq (I := I) (M := M) g 2 V) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hL hRt) (by norm_num)
      _ ≤ Q * covariantJetNormSq (I := I) (M := M) g 2 V := by
        rw [hQdef, hKdef]
        have hjV := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g V
        have hp : 0 ≤ Bq0 R * X := mul_nonneg (hBq0 R hR) hX0
        have hsum : Ca * (Bq0 R * X) + Cb * M1 ≤
            (Ca + Cb) * (Bq0 R * X + M1) := by
          calc
            Ca * (Bq0 R * X) + Cb * M1 ≤
                Ca * (Bq0 R * X) + Cb * M1 +
                  (Ca * M1 + Cb * (Bq0 R * X)) :=
              le_add_of_nonneg_right
                (add_nonneg (mul_nonneg hCa hM1n) (mul_nonneg hCb hp))
            _ = (Ca + Cb) * (Bq0 R * X + M1) := by ring
        calc
          2 * (Ca * (Bq0 R * X) * covariantJetNormSq (I := I) (M := M) g 2 V +
              Cb * M1 * covariantJetNormSq (I := I) (M := M) g 2 V) =
              2 * (Ca * (Bq0 R * X) + Cb * M1) *
                covariantJetNormSq (I := I) (M := M) g 2 V := by ring
          _ ≤ 2 * ((Ca + Cb) * (Bq0 R * X + M1)) *
                covariantJetNormSq (I := I) (M := M) g 2 V :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (by norm_num)) hjV
          _ = (2 * Ca + 2 * Cb) * (Bq0 R * X + M1) *
                covariantJetNormSq (I := I) (M := M) g 2 V := by ring
  have hfin := hspec D Q hQ0 hcore W
  refine hfin.trans ?_
  have hQle : Real.sqrt Q ≤ Real.sqrt
      (Bq R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
        (B0 * D3 + B1 * N + B1 * A * N) ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [hQdef]
    have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0
    have hexp : (B0 * D3 + B1 * N + B1 * A * N) ^ 2 =
        K * (B0c * D3 + B1c * N + B1c * A * N) ^ 2 := by
      simp only [B0, B1]
      rw [show (Real.sqrt K * B0c * D3 + Real.sqrt K * B1c * N +
          Real.sqrt K * B1c * A * N) ^ 2 =
          Real.sqrt K ^ 2 *
            (B0c * D3 + B1c * N + B1c * A * N) ^ 2 from by ring,
        hKsq]
    have hM1le : M1 ≤ (B0c * D3 + B1c * N + B1c * A * N) ^ 2 := by
      rw [hM1def]
      have hle : B0c * D3 + B1c * Nrm + B1c * A * Nrm ≤
          B0c * D3 + B1c * N + B1c * A * N := by
        have h1 : B1c * Nrm ≤ B1c * N :=
          mul_le_mul_of_nonneg_left (by rw [hNrm]; exact hTUn) hB1c
        have h2 : B1c * A * Nrm ≤ B1c * A * N :=
          mul_le_mul_of_nonneg_left (by rw [hNrm]; exact hTUn)
            (mul_nonneg hB1c hA)
        exact add_le_add (add_le_add le_rfl h1) h2
      have hnn : 0 ≤ B0c * D3 + B1c * Nrm + B1c * A * Nrm := by
        have : 0 ≤ Nrm := by rw [hNrm]; exact norm_nonneg _
        have h1 : 0 ≤ B0c * D3 := mul_nonneg hB0c hD3
        have h2 : 0 ≤ B1c * Nrm := mul_nonneg hB1c this
        have h3 : 0 ≤ B1c * A * Nrm :=
          mul_nonneg (mul_nonneg hB1c hA) this
        exact add_nonneg (add_nonneg h1 h2) h3
      exact pow_le_pow_left₀ hnn hle 2
    simp only [Bq]
    rw [hexp, ← hXdef]
    calc
      K * (Bq0 R * X + M1) = K * (Bq0 R * X) + K * M1 := mul_add _ _ _
      _ ≤ K * (Bq0 R * X) +
          K * (B0c * D3 + B1c * N + B1c * A * N) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hM1le hK0) _
      _ = K * Bq0 R * X +
          K * (B0c * D3 + B1c * N + B1c * A * N) ^ 2 := by ring
  calc
    Cs * Real.sqrt Q *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ ≤
      Cs * Real.sqrt
          (Bq R * ((1 + A + A ^ 2) ^ 4 * (D2 ^ 2 + N ^ 2)) +
            (B0 * D3 + B1 * N + B1 * A * N) ^ 2) *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQle hCs) (norm_nonneg _)

theorem metricCorrection_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C, hC, hpair⟩ :=
    metricCorrection_pair (I := I) (M := M) hDim g
  obtain ⟨Bs, hBs, hself⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let H : ℝ := Real.sqrt C
  let B0 : ℝ → ℝ := fun R => H * R * W0 R
  let B1 : ℝ → ℝ := fun R => H * (Bs R + R * W1 R)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = C := by
    simpa only [H] using Real.sq_sqrt hC
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (mul_nonneg hH hR) (hW0 R hR)
  · intro R hR
    exact mul_nonneg hH
      (add_nonneg (hBs R hR) (mul_nonneg hR (hW1 R hR)))
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0
    hδT hδU hδZ R A D2 D3 hR hA hD2 hD3
    hT2 hU2 hT3 hTU2 hTU3
  let WT : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g)
  let WD : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
      metricLoweredConnectionDifference (I := I) (M := M) g gU g)
  let X : ℝ := W0 R * D3 + W1 R * D2 + W1 R * A * D2
  let S : ℝ := Bs R * A * D2
  let Y : ℝ := R * X
  have hWT : WT ≤ (Bs R * A) ^ 2 := by
    simpa only [WT] using hself gT T hT hTtie
      hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  have hWD : WD ≤ X ^ 2 := by
    simpa only [WD, X] using
      hw gT gU g T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hWT0 : 0 ≤ WT := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hWD0 : 0 ≤ WD := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX0 : 0 ≤ X :=
    add_nonneg
      (add_nonneg (mul_nonneg (hW0 R hR) hD3)
        (mul_nonneg (hW1 R hR) hD2))
      (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
  have hS0 : 0 ≤ S :=
    mul_nonneg (mul_nonneg (hBs R hR) hA) hD2
  have hY0 : 0 ≤ Y := mul_nonneg hR hX0
  have hfirst :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT ≤ S ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT ≤
          D2 ^ 2 * (Bs R * A) ^ 2 :=
        mul_le_mul hTU2 hWT hWT0 (sq_nonneg D2)
      _ = S ^ 2 := by
        simp only [S]
        ring
  have hsecond :
      covariantJetNormSq (I := I) (M := M) g 2 U * WD ≤ Y ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U * WD ≤
          R ^ 2 * X ^ 2 :=
        mul_le_mul hU2 hWD hWD0 (sq_nonneg R)
      _ = Y ^ 2 := by
        simp only [Y]
        ring
  have hraw := hpair gT gU g T U
  change covariantJetNormSq (I := I) (M := M) g 2
      (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
    C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
      covariantJetNormSq (I := I) (M := M) g 2 U * WD) at hraw
  have hCSY :
      C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
          covariantJetNormSq (I := I) (M := M) g 2 U * WD) ≤
        C * (S ^ 2 + Y ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC
  have hquad :
      C * (S ^ 2 + Y ^ 2) ≤ (H * S + H * Y) ^ 2 := by
    rw [show C * (S ^ 2 + Y ^ 2) =
        (H * S) ^ 2 + (H * Y) ^ 2 by
      rw [← hHsq]
      ring]
    nlinarith only [mul_nonneg (mul_nonneg hH hS0) (mul_nonneg hH hY0)]
  have hlin :
      H * S + H * Y ≤
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 := by
    have hextra : 0 ≤ H * Bs R * D2 :=
      mul_nonneg (mul_nonneg hH (hBs R hR)) hD2
    simp only [S, Y, X, B0, B1]
    nlinarith only [hextra]
  have hlin0 : 0 ≤ H * S + H * Y :=
    add_nonneg (mul_nonneg hH hS0) (mul_nonneg hH hY0)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
          metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
      C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
        covariantJetNormSq (I := I) (M := M) g 2 U * WD) := hraw
    _ ≤ C * (S ^ 2 + Y ^ 2) := hCSY
    _ ≤ (H * S + H * Y) ^ 2 := hquad
    _ ≤ (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 :=
      pow_le_pow_left₀ hlin0 hlin 2

theorem metricCorrection_tame_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C, hC, hpair⟩ :=
    metricCorrection_pair_h1 (I := I) (M := M) hDim g
  obtain ⟨Bs, hBs, hself⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let H : ℝ := Real.sqrt C
  let B0 : ℝ → ℝ := fun R => H * R * W0 R
  let B1 : ℝ → ℝ := fun R => H * (Bs R + R * W1 R)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = C := by
    simpa only [H] using Real.sq_sqrt hC
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (mul_nonneg hH hR) (hW0 R hR)
  · intro R hR
    exact mul_nonneg hH
      (add_nonneg (hBs R hR) (mul_nonneg hR (hW1 R hR)))
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0
    hδT hδU hδZ R A D2 hR hA hD2 hT2 hU2 hT3 hTU2
  let WT : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g)
  let WD : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
      metricLoweredConnectionDifference (I := I) (M := M) g gU g)
  let X : ℝ := W0 R * D2 + W1 R * A * D2
  let S : ℝ := Bs R * A * D2
  let Y : ℝ := R * X
  have hWT2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        (Bs R * A) ^ 2 := by
    exact hself gT T hT hTtie
      hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  have hWT : WT ≤ (Bs R * A) ^ 2 := by
    exact (covariantJetNormSq_mono (I := I) (M := M) g
      (by omega : 1 ≤ 2)
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g)).trans hWT2
  have hWD : WD ≤ X ^ 2 := by
    simpa only [WD, X] using
      hw gT gU g T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 hR hA hD2 hU2 hT3 hTU2
  have hWT0 : 0 ≤ WT := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hWD0 : 0 ≤ WD := covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX0 : 0 ≤ X :=
    add_nonneg
      (mul_nonneg (hW0 R hR) hD2)
      (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
  have hS0 : 0 ≤ S :=
    mul_nonneg (mul_nonneg (hBs R hR) hA) hD2
  have hY0 : 0 ≤ Y := mul_nonneg hR hX0
  have hfirst :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT ≤ S ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT ≤
          D2 ^ 2 * (Bs R * A) ^ 2 :=
        mul_le_mul hTU2 hWT hWT0 (sq_nonneg D2)
      _ = S ^ 2 := by
        simp only [S]
        ring
  have hsecond :
      covariantJetNormSq (I := I) (M := M) g 2 U * WD ≤ Y ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U * WD ≤
          R ^ 2 * X ^ 2 :=
        mul_le_mul hU2 hWD hWD0 (sq_nonneg R)
      _ = Y ^ 2 := by
        simp only [Y]
        ring
  have hraw := hpair gT gU T U
  change covariantJetNormSq (I := I) (M := M) g 1
      (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
    C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
      covariantJetNormSq (I := I) (M := M) g 2 U * WD) at hraw
  have hCSY :
      C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
          covariantJetNormSq (I := I) (M := M) g 2 U * WD) ≤
        C * (S ^ 2 + Y ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC
  have hquad :
      C * (S ^ 2 + Y ^ 2) ≤ (H * S + H * Y) ^ 2 := by
    rw [show C * (S ^ 2 + Y ^ 2) =
        (H * S) ^ 2 + (H * Y) ^ 2 by
      rw [← hHsq]
      ring]
    nlinarith only [mul_nonneg (mul_nonneg hH hS0) (mul_nonneg hH hY0)]
  have hlin :
      H * S + H * Y = B0 R * D2 + B1 R * A * D2 := by
    simp only [S, Y, X, B0, B1]
    ring
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
          metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
      C * (covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT +
        covariantJetNormSq (I := I) (M := M) g 2 U * WD) := hraw
    _ ≤ C * (S ^ 2 + Y ^ 2) := hCSY
    _ ≤ (H * S + H * Y) ^ 2 := hquad
    _ = (B0 R * D2 + B1 R * A * D2) ^ 2 := by rw [hlin]

theorem firstOrderAction_difference_sobolev_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (A B : LowerScaleActionCoefficients g) :
    (tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (A.firstOrderActionThirdToSecondOrder (I := I) (M := M) -
            B.firstOrderActionThirdToSecondOrder (I := I) (M := M)) =
      (A.firstOrderActionSecondToFirstOrder (I := I) (M := M) -
          B.firstOrderActionSecondToFirstOrder (I := I) (M := M)).comp
        (tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)) := by
  have hA := first_order_action_sobolev_extensions_commute (I := I) (M := M) hDim g A
  have hB := first_order_action_sobolev_extensions_commute (I := I) (M := M) hDim g B
  apply ContinuousLinearMap.ext
  intro W
  have hAW := congrArg (fun L => L W) hA
  have hBW := congrArg (fun L => L W) hB
  simp only [ContinuousLinearMap.comp_apply] at hAW hBW
  simp only [ContinuousLinearMap.comp_apply,
    sub_apply, map_sub]
  rw [hAW, hBW]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem firstOrderAction_subtract
    (g : SmoothRiemannianMetric I M)
    (A B : LowerScaleActionCoefficients g) (T U : SmoothCcTensor g 0 2) :
    A.firstOrderAction (I := I) (M := M) T - B.firstOrderAction (I := I) (M := M) U =
      A.firstOrderAction (I := I) (M := M) (T - U) +
        (A.firstOrderCoefficientDifference B).firstOrderAction
          (I := I) (M := M) U := by
  simp only [LowerScaleActionCoefficients.firstOrderAction, LowerScaleActionCoefficients.firstOrderCoefficientDifference,
    iteratedCovGrad_sub, operatorFieldApplication_sub_left, app_sub_right]
  module

theorem lowResidual_sub
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    (hU : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g U x v w =
        ccTensorBilin (I := I) g U x w v)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2)
    (hU2 : covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2)
    (hT3 : covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2)
    (hU3 : covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2) :
    let hδ_lt : δ < 1 :=
      lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
    let LT : LowerScaleActionCoefficients g :=
      lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ
    lowerScaleResidual (I := I) (M := M) g T hδ_lt hδT hδZ -
        lowerScaleResidual (I := I) (M := M) g U hδ_lt hδU hδZ =
      LT.firstOrderAction (I := I) (M := M) (T - U) +
        (lowerScaleDiff (I := I) (M := M) g T U
          hδ_lt hδT hδU hδZ).firstOrderAction (I := I) (M := M) U := by
  obtain ⟨_, _, hdiag⟩ :=
    exists_lowerScaleResidual_secondOrder_bound (I := I) (M := M) hDim g
  dsimp only
  have hT_eq :=
    (hdiag T hT hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3).1
  have hU_eq :=
    (hdiag U hU hδ_le hδ0 hδU hδZ R A hR hA hU2 hU3).1
  rw [hT_eq, hU_eq]
  exact firstOrderAction_subtract (I := I) (M := M) g
    (lowerScaleActionCoefficients (I := I) (M := M) g g T
      (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ)
    (lowerScaleActionCoefficients (I := I) (M := M) g g U
      (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ) T U

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
