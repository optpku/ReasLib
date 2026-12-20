/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.LinearTerms
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.FirstOrderLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference

open DifferentialGeometry.Analysis.Spectral
  (reindexedPureTrace cometricDoublePairTraceCoefficient pairTracePermutation
    operatorFieldComposition_permCoeff_left covariantJetNormSq_comp_permCoeff)
open DifferentialGeometry.Analysis.Sobolev
  (exists_operatorFieldComposition_jet_estimates covariantJetNormSq_slotExtendIter_le
    covariantJetNormSq_slotInsertEndoCc_le covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le
    covariantJetNormSq_cometricRaiseSlot0Field covariantJetNormSq_smul_le_of_abs_le
    covariantJetNormSq_permutedSlotExtension_le permutedSlotExtension permutedSlotExtension_sub
    covariantJetNormSq_add_le_sq)

section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev
  (termSlotEndoCc_toSection termSlotFib termSlotFib_apply_eval
    metricConnectionDifferenceLoweredCoefficient rsDomDomCongrSection_toSection)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldApplication_add_left operatorFieldApplication_assoc
    operatorFieldApplication_smul_right operatorFieldApplication_toSection ccOperatorFieldComp
    operatorFieldComposition_smul_left operatorFieldComposition_smul_right operatorFieldComposition_sub_right
    operatorFieldComposition_toSection operatorFieldComposition_zero_eq_operatorFieldApply
    deTurckLieTopOrderPairingFamily metricComparisonEndomorphismField permCoeff pureTrace
    pureTrace_toSection tensorRSDomDomCongr slotExtend slotExtend_sub slotExtendIter toModel_rsDomDomCongr_apply)
open DifferentialGeometry.Geometry.Connection
  (slotInsertEndoCc slotInsertEndoCc_add slotInsertEndoCc_smul unitZeroSec)
open DifferentialGeometry.Tensor0SBundle (slotInsertEndomorphism_apply_eval)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

namespace LieCorrectionZeroFiberOperators

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne

private abbrev lieCorrectionZeroVectorBundleTracePermutation :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation

end LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifferenceContravariantInsertionField_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceContravariantInsertionField (I := I) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have h := connIns_joint (I := I) g T 0 hδ hδZ
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 3 4 ℝ E)
    (E := fun x : M => TensorRSSpace 3 4 I x) p.1 z) ?_
  rw [connectionDifferenceContravariantInsertionField_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciCometricFourTraceCastG0_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciCometricFourTraceCastG0 (I := I) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 4 ℝ E) (V₁ := fun x : M => Tensor0SSpace 4 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (ricciCometricFourTraceCastG0 (I := I) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2)).toSection p.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun x : M => Tensor0SSpace 4 I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h := fourTrace_joint (I := I) g T 0 hδ hδZ
    (fun p : M × ℝ => Y p.1) hY
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun x : M => Tensor0SSpace 2 I x) p.1 z) ?_
  rw [ricciCometricFourTraceCastG0_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifferenceInsertionInnerActionCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 3
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  change JointlySmoothCcTensorFamily (I := I) g 3 3
    (metricPerturbationPathDomain δ δ)
    (fun t => ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)))
  exact JointlySmoothCcTensorFamily.comp (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.const (I := I) (M := M) g
      (S := metricPerturbationPathDomain δ δ)
      (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W))
    (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_joint
      (I := I) (M := M) g T hδ hδZ)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciQuadraticKernelDerivativeNestedTerm_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W mid out) := by
  let S := metricPerturbationPathDomain δ δ
  have hinner := connectionDifferenceInsertionInnerActionCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
  have hmid := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g mid)
  have hconn := connectionDifferenceContravariantInsertionField_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g out)
  have h₁ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hmid hinner
  have h₂ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hconn h₁
  have h₃ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hout h₂
  simpa only [ricciQuadraticKernelDerivativeNestedTerm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticConnectionBlock] using h₃

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciQuadraticKernelDerivativeDirectTerm_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (out : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W out) := by
  let S := metricPerturbationPathDomain δ δ
  have hinner := connectionDifferenceInsertionInnerActionCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
  have hconn := connectionDifferenceContravariantInsertionField_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g out)
  have h₁ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hconn hinner
  have h₂ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hout h₁
  simpa only [ricciQuadraticKernelDerivativeDirectTerm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticConnectionBlock] using h₂

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceQuadraticDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  let S := metricPerturbationPathDomain δ δ
  have h₀ := ricciQuadraticKernelDerivativeNestedTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    perm3102 perm43201
  have h₁ := ricciQuadraticKernelDerivativeNestedTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    perm3102 perm42301
  have h₂ := ricciQuadraticKernelDerivativeNestedTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    perm3120 perm43102
  have h₃ := ricciQuadraticKernelDerivativeDirectTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ perm41302
  have h₄ := ricciQuadraticKernelDerivativeDirectTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ perm41203
  have h₅ := ricciQuadraticKernelDerivativeNestedTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    perm3120 perm42103
  have hker := JointlySmoothCcTensorFamily.add (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.add (I := I) (M := M) g
      (JointlySmoothCcTensorFamily.add (I := I) (M := M) g
        (JointlySmoothCcTensorFamily.add (I := I) (M := M) g
          (JointlySmoothCcTensorFamily.add (I := I) (M := M) g h₀ h₁) h₂) h₃) h₄) h₅
  have htrace := ricciCometricFourTraceCastG0_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g htrace hker
  simpa only [ricciConnectionDifferenceQuadraticDerivativeCoefficient, ricciQuadraticKernelDerivativeCoefficient, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticKernelSum, id_eq] using hout

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem reindexedPureTrace_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (p : ℕ) (σ : Equiv.Perm (Fin (p + 2))) :
    JointlySmoothCcTensorFamily (I := I) g (p + 2) p
      (metricPerturbationPathDomain δ δ)
      (fun t => reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) p σ) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel (p + 2) ℝ E)
    (V₁ := fun x : M => Tensor0SSpace (p + 2) I x)
    (F₂ := Tensor0SModel p ℝ E) (V₂ := fun x : M => Tensor0SSpace p I x)
    (φ := fun q : M × ℝ =>
      (reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) p σ).toSection q.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun x : M => Tensor0SSpace (p + 2) I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hperm := domDomCongrField_jointContMDiffOn (I := I) σ
    (S := metricPerturbationPathDomain δ δ)
    (fun q : M × ℝ => Y q.1) hY
  have htr := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn
    (I := I) (p := p) g T 0 hδ hδZ _ hperm
  refine htr.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun x : M => Tensor0SSpace p I x) q.1 z) ?_
  rw [show
      ((reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) p σ).toSection q.1)
          (Y q.1) =
        DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroTraceStep (I := I)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) p σ q.1 (Y q.1) from
      congrArg (fun L => L (Y q.1))
        (reindexedPureTrace_toSection (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) p σ q.1),
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroTraceStep,
    ContinuousLinearMap.comp_apply, Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem pureTrace_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (p : ℕ) :
    JointlySmoothCcTensorFamily (I := I) g (p + 2) p
      (metricPerturbationPathDomain δ δ)
      (fun t => pureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) p) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel (p + 2) ℝ E)
    (V₁ := fun x : M => Tensor0SSpace (p + 2) I x)
    (F₂ := Tensor0SModel p ℝ E) (V₂ := fun x : M => Tensor0SSpace p I x)
    (φ := fun q : M × ℝ =>
      (pureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) p).toSection q.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun x : M => Tensor0SSpace (p + 2) I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have htr := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn
    (I := I) (p := p) g T 0 hδ hδZ (fun q : M × ℝ => Y q.1) hY
  refine htr.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun x : M => Tensor0SSpace p I x) q.1 z) ?_
  rw [pureTrace_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cometricDoublePairTraceCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 6 2
      (metricPerturbationPathDomain δ δ)
      (fun t => cometricDoublePairTraceCoefficient g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have h₂ := pureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ 2
  have h₄ := pureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ 4
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g h₂ h₄
  simpa only [cometricDoublePairTraceCoefficient] using hout

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem reindexedCometricDoubleTrace_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 4 2
      (metricPerturbationPathDomain δ δ)
      (fun t => reindexedCometricDoubleTrace (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 4 ℝ E) (V₁ := fun x : M => Tensor0SSpace 4 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun q : M × ℝ =>
      (reindexedCometricDoubleTrace (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)).toSection q.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun x : M => Tensor0SSpace 4 I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have htr := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn
    (I := I) (p := 2) g T 0 hδ hδZ
    (fun q : M × ℝ => Y q.1) hY
  refine htr.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun x : M => Tensor0SSpace 2 I x) q.1 z) ?_
  exact congrArg (fun L => L (Y q.1))
    (reindexedCometricDoubleTrace_toSection (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) q.1)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 1 4
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 4 ℝ E) (V₂ := fun x : M => Tensor0SSpace 4 I x)
    (φ := fun q : M × ℝ =>
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)).toSection q.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun x : M => Tensor0SSpace 1 I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hM := metricConnectionDifferenceLowered_selfFam_jointContMDiffOn
    (I := I) g T 0 hδ hδZ
  have hprod := jointTensor0SProd_local (I := I) (p := 1) (q := 3)
    (S := metricPerturbationPathDomain δ δ)
    (fun q : M × ℝ => Y q.1)
    (fun q : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)
      (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g q.1)
    hY hM
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun x : M => Tensor0SSpace 4 I x) q.1
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) q.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)
            (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g q.1)
          (Y q.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) := by
    refine hprod.congr (fun q _ => ?_)
    refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
      (E := fun x : M => Tensor0SSpace 4 I x) q.1 z) ?_
    rw [Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have hperm := domDomCongrField_jointContMDiffOn (I := I)
    LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation
    (S := metricPerturbationPathDomain δ δ) _ hprod'
  refine hperm.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
    (E := fun x : M => Tensor0SSpace 4 I x) q.1 z) ?_
  rw [show
      ((lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)).toSection q.1) (Y q.1) =
        Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 LieCorrectionZeroFiberOperators.lieCorrectionZeroVectorBundleTracePermutation q.1
          (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 1) (q := 3) q.1
            (metricConnectionDifferenceLoweredFib (I := I)
              (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)
              (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g q.1)
            (Y q.1)) from rfl,
    Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroVectorBundleDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  have hconn : JointlySmoothCcTensorFamily (I := I) g 3 3
      (metricPerturbationPathDomain δ δ)
      (fun t => RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_joint (I := I) (M := M) g T hδ hδZ
  have htr : JointlySmoothCcTensorFamily (I := I) g 3 1
      (metricPerturbationPathDomain δ δ)
      (fun t => reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) 1
        (Equiv.refl (Fin 3))) := by
    simpa only using reindexedPureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
      1 (Equiv.refl (Fin 3))
  have hraise := JointlySmoothCcTensorFamily.const (I := I) (M := M) g
    (S := metricPerturbationPathDomain δ δ)
    (cometricRaiseSlot0Field (I := I) (M := M) g 0 W)
  have hmcd := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hriem := reindexedCometricDoubleTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have h₁ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g htr hconn
  have h₂ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hraise h₁
  have h₃ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hmcd h₂
  have h₄ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hriem h₃
  have hcore : JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
    simpa only [lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient] using h₄
  have hcore' : JointlySmoothCcTensorFamily g 3 2 (metricPerturbationPathDomain δ δ)
    (fun t => lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := hcore
  have hs := JointlySmoothCcTensorFamily.smul g (2 : ℝ) hcore'
  simpa only [JointlySmoothCcTensorFamily, lieCorrectionZeroVectorBundleDerivativeCoefficient] using hs

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_apply_unitTensor
    (g gm gB : SmoothRiemannianMetric I M) (x : M) :
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB).toSection x)
        (unitTensor (I := I) (M := M) x)) =
      metricConnectionDifferenceLoweredFib (I := I) gm gm gB x := by
  rw [show
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB).toSection x)
          (unitTensor (I := I) (M := M) x)) =
        (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (metricConnectionDifferenceLoweredFib (I := I) gm gm gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem slotExtendedMetricConnectionDifferenceLoweredCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 6
      (metricPerturbationPathDomain δ δ)
      (fun t => slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 3 ℝ E) (V₁ := fun x : M => Tensor0SSpace 3 I x)
    (F₂ := Tensor0SModel 6 ℝ E) (V₂ := fun x : M => Tensor0SSpace 6 I x)
    (φ := fun q : M × ℝ =>
      (slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g)).toSection q.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun x : M => Tensor0SSpace 3 I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hM := metricConnectionDifferenceLowered_selfFam_jointContMDiffOn
    (I := I) g T 0 hδ hδZ
  have hK : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun x : M => Tensor0SSpace 3 I x) q.1
        ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 3 I q.1 from
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g).toSection q.1)
          (unitTensor (I := I) (M := M) q.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) := by
    refine hM.congr (fun q _ => ?_)
    exact congrArg (fun z => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
      (E := fun x : M => Tensor0SSpace 3 I x) q.1 z)
      (metricConnectionDifferenceLoweredCoefficient_apply_unitTensor (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g q.1)
  have hprod := jointTensor0SProd_local (I := I) (p := 3) (q := 3)
    (S := metricPerturbationPathDomain δ δ)
    (fun q : M × ℝ => Y q.1)
    (fun q : M × ℝ =>
      (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 3 I q.1 from
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g).toSection q.1)
        (unitTensor (I := I) (M := M) q.1))
    hY hK
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun x : M => Tensor0SSpace 6 I x) q.1
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) q.1
          ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 3 I q.1 from
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g).toSection q.1)
            (unitTensor (I := I) (M := M) q.1))
          (Y q.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) := by
    refine hprod.congr (fun q _ => ?_)
    refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun x : M => Tensor0SSpace 6 I x) q.1 z) ?_
    rw [Tensor0SSpace.rightProductContinuousLinearMap_apply]
  refine hprod'.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
    (E := fun x : M => Tensor0SSpace 6 I x) q.1 z) ?_
  exact DifferentialGeometry.Analysis.Spectral.slotExtendIter_zero_apply g 3 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) g) q.1 (Y q.1)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (σlast : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g W σlast) := by
  let S := metricPerturbationPathDomain δ δ
  have hQ : JointlySmoothCcTensorFamily (I := I) g 5 3 S
      (fun t => reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) 3
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) := by
    simpa only [S] using reindexedPureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
      3 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  have h₄ : JointlySmoothCcTensorFamily (I := I) g 6 4 S
      (fun t => reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) 4
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) := by
    simpa only [S] using reindexedPureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
      4 LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  have h₂ : JointlySmoothCcTensorFamily (I := I) g 4 2 S
      (fun t => reindexedPureTrace g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) 2 σlast) := by
    simpa only [S] using reindexedPureTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ 2 σlast
  have hslot : JointlySmoothCcTensorFamily (I := I) g 3 6 S
      (fun t => slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g)) := by
    simpa only [S] using slotExtendedMetricConnectionDifferenceLoweredCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hbase := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 5
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
      (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g))
  have h₁ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hQ hbase
  have h₂' := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hslot h₁
  have h₃ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g h₄ h₂'
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g h₂ h₃
  simpa only [lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient] using hout

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroMixedConnectionDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g W) := by
  have hA := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have hB := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hadd := JointlySmoothCcTensorFamily.add (I := I) (M := M) g hA hB
  have hadd' : JointlySmoothCcTensorFamily g 3 2 (metricPerturbationPathDomain δ δ)
    (fun t =>
        lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g W
            LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g W
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := hadd
  have hs := JointlySmoothCcTensorFamily.smul g (2 : ℝ) hadd'
  simpa only [JointlySmoothCcTensorFamily, lieCorrectionZeroMixedConnectionDerivativeCoefficient] using hs

omit [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T W : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) W) := by
  have hA := ricciConnectionDifferenceQuadraticDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T W hδ hδZ
  have hD : JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)
        (ccTensor02Symm (I := I) (M := M) g W)) :=
    RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient_joint (I := I) (M := M) g T
      (ccTensor02Symm (I := I) (M := M) g W) hδ hδZ
  simpa only [ricciConnectionDifferenceDerivativeCoefficient] using JointlySmoothCcTensorFamily.add (I := I) (M := M) g hA hD

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma termSlotFib_toModel_apply (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) (v : Fin (s + 1 + 1) → E) :
    Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x Term D) v =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Tensor0SBundle.slotInsertEndomorphism
          (I := I) (M := M) (s + 1) 0 x
          (Term ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) D)
        (Matrix.vecTail v) := by
  exact termSlotFib_apply_eval (I := I) (M := M) s x Term D
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_eq_permuted_connection_insertion
    (g gm : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gm =
      ccOperatorFieldComp (I := I) (M := M) g 3 4 4
        (permCoeff (I := I) (M := M) g perm42301)
        (connectionDifferenceContravariantInsertionField (I := I) g gm) := by
  rw [operatorFieldComposition_permCoeff_left (I := I) (M := M) g perm42301]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [deTurckLieCovariantDerivativeSecondOrderCoefficient, termSlotEndoCc_toSection,
    rsDomDomCongrSection_toSection]
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.toModel
      (termSlotFib (I := I) (M := M) 2 x
        (connectionDifferenceEndomorphism (I := I) (M := M) g gm x) D) v =
    Tensor0SSpace.toModel
      ((tensorRSDomDomCongr perm42301
        ((connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x)) D) v
  rw [termSlotFib_toModel_apply, slotInsertEndomorphism_apply_eval]
  rw [toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [connectionDifferenceContravariantInsertionField_toSection, connContr21_insert]
  rw [connectionDifferenceEndomorphism_apply]
  congr 1
  funext k
  fin_cases k <;> simp [perm42301] <;> rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  let S := metricPerturbationPathDomain δ δ
  have hp := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g perm42301)
  have hi := connectionDifferenceContravariantInsertionField_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hp hi
  simpa only [S, deTurckLieCovariantDerivativeSecondOrderCoefficient_eq_permuted_connection_insertion] using hout

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricComparisonSlotInsertion_metricPerturbationPath_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {t : ℝ} (ht : t ∈ metricPerturbationPathDomain δ δ) :
    slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g) =
      slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g g) +
        t • slotInsertEndoCc (I := I) (M := M) g 2
          (symmRaiseEndo (I := I) (M := M) g T) := by
  have htie : ∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath (I := I) g T 0 hδ hδZ t).inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g (t • T) x u v := by
    intro x u v
    rw [metricPerturbationPath_inner_of_mem (I := I) g T 0 hδ hδZ ht]
    simp only [convexPerturbation, smul_zero, zero_add]
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hrev := DifferentialGeometry.Analysis.Sobolev.metricComparisonEndomorphismField_sub_reverse
    g (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g
      (t • T) (0 : SmoothCcTensor g 0 2) htie hzero
  rw [sub_zero, symmRaiseEndo_smul] at hrev
  have hfull :
      metricComparisonEndomorphismField (I := I) (M := M)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g =
        metricComparisonEndomorphismField (I := I) (M := M) g g +
          t • symmRaiseEndo (I := I) (M := M) g T := by
    calc
      _ = t • symmRaiseEndo (I := I) (M := M) g T +
          metricComparisonEndomorphismField (I := I) (M := M) g g :=
        (sub_eq_iff_eq_add.mp hrev)
      _ = _ := add_comm _ _
  rw [hfull, slotInsertEndoCc_add, slotInsertEndoCc_smul]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricComparisonSlotInsertion_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 3
      (metricPerturbationPathDomain δ δ)
      (fun t => slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g)) := by
  let S := metricPerturbationPathDomain δ δ
  let A₀ := slotInsertEndoCc (I := I) (M := M) g 2
    (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let A₁ := slotInsertEndoCc (I := I) (M := M) g 2
    (symmRaiseEndo (I := I) (M := M) g T)
  have h₀ := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S) A₀
  have h₁ := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S) A₁)
  have hout := JointlySmoothCcTensorFamily.add (I := I) (M := M) g h₀ h₁
  refine hout.congr (fun p hp => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 3 3 ℝ E)
    (E := fun x : M => TensorRSSpace 3 3 I x) p.1 z) ?_
  change (slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M)
        (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) g)).toSection p.1 =
    (A₀ + p.2 • A₁).toSection p.1
  rw [metricComparisonSlotInsertion_metricPerturbationPath_eq (I := I) (M := M) g T hδ hδZ hp.2]

noncomputable def connectionDifferenceMetricLoweringCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gm g))
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem connectionDifferenceMetricLoweringCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 3
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  let S := metricPerturbationPathDomain δ δ
  have hins := metricComparisonSlotInsertion_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hperm := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g (finRotate 3))
  have hconn : JointlySmoothCcTensorFamily (I := I) g 3 3 S
      (fun t => RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
    simpa only [S] using RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_joint
      (I := I) (M := M) g T hδ hδZ
  have hinner := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hperm hconn
  have hout := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hins hinner
  simpa only [S, connectionDifferenceMetricLoweringCoefficient] using hout

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceMetricLoweringCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    operatorFieldApply (I := I) (M := M) g 3 3
        (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gm)
        (covGrad (I := I) (M := M) g 0 2 T) =
      connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gm := by
  rw [connectionDifferenceMetricLoweringCoefficient]
  rw [← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc]
  have hconn : operatorFieldApply (I := I) (M := M) g 3 3
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)
      (covGrad (I := I) (M := M) g 0 2 T) =
      metricLoweredConnectionDifferenceCoefficient (I := I) g gm := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm T hT htie
  rw [hconn]
  have hperm : operatorFieldApply (I := I) (M := M) g 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) =
      domDomCongrSection (I := I) g (finRotate 3)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldComposition_permCoeff_zero (I := I) (M := M) g (finRotate 3)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm)
  rw [hperm]
  rfl

noncomputable def connectionDifferenceQuadraticCurvatureDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 4 :=
  quadraticCurvatureProduct g (deTurckLieCovariantDerivativeSecondOrderCoefficient g gm)
    (connectionDifferenceMetricLoweringCoefficient g gm)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifferenceQuadraticCurvatureDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 4
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have harm := deTurckLieCovariantDerivativeSecondOrderCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have homega := connectionDifferenceMetricLoweringCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  exact JointlySmoothCcTensorFamily.curvatureProduct g harm homega

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceQuadraticCurvatureDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    operatorFieldApply (I := I) (M := M) g 3 4
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm)
        (covGrad (I := I) (M := M) g 0 2 T) =
      connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm := by
  rw [connectionDifferenceQuadraticCurvatureDerivativeCoefficient,
    operatorFieldApply_quadraticCurvatureProduct, connectionDifferenceMetricLoweringCoefficient_apply
      g gm T hT htie, connectionDifferenceQuadraticCurvatureTerm_eq_product]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceQuadraticCurvatureTerm_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 0 4
      (metricPerturbationPathDomain δ δ)
      (fun t => connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  let S := metricPerturbationPathDomain δ δ
  have hQ := connectionDifferenceQuadraticCurvatureDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hdT := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (covGrad (I := I) (M := M) g 0 2 T)
  have hsdT := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hdT
  have happ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hQ hsdT
  refine happ.congr (fun q hq => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 0 4 ℝ E)
    (E := fun x : M => TensorRSSpace 0 4 I x) q.1 z) ?_
  have hsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (q.2 • T) x u v =
        ccTensorBilin (I := I) g (q.2 • T) x v u := by
    intro x u v
    simp only [ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => q.2 * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have htie : ∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2).inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g (q.2 • T) x u v := by
    intro x u v
    rw [← show convexPerturbation (I := I) g T 0 q.2 = q.2 • T by
      simp only [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hδ hδZ hq.2 x u v
  have heq := connectionDifferenceQuadraticCurvatureDerivativeCoefficient_apply (I := I) (M := M) g
    (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) (q.2 • T) hsymm htie
  have hsec := congrArg
    (fun A : SmoothCcTensor g 0 4 => A.toSection q.1) heq
  simpa only [S, operatorFieldComposition_zero_eq_operatorFieldApply, covGrad_smul] using hsec.symm

noncomputable def lieCorrectionQuadraticZeroCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 6 2
    (cometricDoublePairTraceCoefficient g gm)
    (permutedSlotExtension g 0 4 2 pairTracePermutation
      (connectionDifferenceQuadraticCurvatureTerm g gm))

noncomputable def lieCorrectionCurvatureZeroCoefficient
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (s : ℝ) :
    SmoothCcTensor g 2 2 :=
  (-1 : ℝ) •
    ccOperatorFieldComp (I := I) (M := M) g 2 6 2
      (cometricDoublePairTraceCoefficient g gm)
      (permutedSlotExtension g 0 4 2 pairTracePermutation
        ((-(s / 2)) • riemannCurvatureCoefficientField g T))

omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivative_affineZero_decomposition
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
    let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps s) -
      lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g gm =
        lieCorrectionCurvatureZeroCoefficient (I := I) (M := M) g gm T s := by
  dsimp only
  change RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g T hδ hδZ s - _ = _
  rw [RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_eq g T hT hδ_lt hδ hδZ hs,
    deTurckLieCovariantDerivativeRemainderTensor_eq g T hδ hδZ s]
  simp only [lieCorrectionQuadraticZeroCoefficient, lieCorrectionCurvatureZeroCoefficient,
    permutedSlotExtension_sub, operatorFieldComposition_sub_right]
  module

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionQuadraticZeroCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  let S := metricPerturbationPathDomain δ δ
  have hlr := connectionDifferenceQuadraticCurvatureTerm_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hT hδ hδZ
  have hslot := JointlySmoothCcTensorFamily.extendSlots g 2 hlr
  have hperm := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g pairTracePermutation)
  have hmid := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hperm hslot
  have hpair := cometricDoublePairTraceCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  simpa only [S, lieCorrectionQuadraticZeroCoefficient, permutedSlotExtension,
    operatorFieldComposition_permCoeff_left] using
    JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hpair hmid

noncomputable def lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 6 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 5 6
    (slotExtendIter (I := I) (M := M) g 3 4 2
      (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
    (tensorThreeTwoProductCoefficient (I := I) (M := M) g T)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_apply
    (g gm : SmoothRiemannianMetric I M)
    (D : SmoothCcTensor g 0 3) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 3 6
        (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm W) D =
      operatorFieldApply (I := I) (M := M) g 2 6
        (slotExtendIter (I := I) (M := M) g 0 4 2
          (operatorFieldApply (I := I) (M := M) g 3 4
            (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) D)) W := by
  have hprod : operatorFieldApply (I := I) (M := M) g 3 5
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) D =
      operatorFieldApply (I := I) (M := M) g 2 5
        (slotExtendIter (I := I) (M := M) g 0 3 2 D) W := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      tensorThreeTwoProductCoefficient_apply (I := I) (M := M) g D W
  have hslot : ccOperatorFieldComp (I := I) (M := M) g 2 5 6
      (slotExtendIter (I := I) (M := M) g 3 4 2
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
      (slotExtendIter (I := I) (M := M) g 0 3 2 D) =
      slotExtendIter (I := I) (M := M) g 0 4 2
        (operatorFieldApply (I := I) (M := M) g 3 4
          (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) D) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldComposition_slotExtendIter_two_apply (I := I) (M := M) g 0 3 4
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) D
  rw [lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient]
  calc
    _ = operatorFieldApply (I := I) (M := M) g 5 6
          (slotExtendIter (I := I) (M := M) g 3 4 2
            (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
          (operatorFieldApply (I := I) (M := M) g 3 5
            (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) D) :=
      (operatorFieldApplication_assoc (I := I) (M := M) g 3 5 6 _ _ _).symm
    _ = operatorFieldApply (I := I) (M := M) g 5 6
          (slotExtendIter (I := I) (M := M) g 3 4 2
            (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
          (operatorFieldApply (I := I) (M := M) g 2 5
            (slotExtendIter (I := I) (M := M) g 0 3 2 D) W) := by
      rw [hprod]
    _ = operatorFieldApply (I := I) (M := M) g 2 6
          (ccOperatorFieldComp (I := I) (M := M) g 2 5 6
            (slotExtendIter (I := I) (M := M) g 3 4 2
              (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
            (slotExtendIter (I := I) (M := M) g 0 3 2 D)) W :=
      operatorFieldApplication_assoc (I := I) (M := M) g 2 5 6 _ _ _
    _ = _ := by rw [hslot]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 6
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := by
  let S := metricPerturbationPathDomain δ δ
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 3 ℝ E) (V₁ := fun x : M => Tensor0SSpace 3 I x)
    (F₂ := Tensor0SModel 6 ℝ E) (V₂ := fun x : M => Tensor0SSpace 6 I x)
    (φ := fun q : M × ℝ =>
      (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) T).toSection q.1)
    (S := S)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun x : M => Tensor0SSpace 3 I x) q.1 (Y q.1))
      ((Set.univ : Set M) ×ˢ S) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hQ := connectionDifferenceQuadraticCurvatureDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hQY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hQ hY
  have hT := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S) T
  have hunit : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) q.1
        (unitTensor (I := I) (M := M) q.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (unitZeroSec (I := I) (M := M)).contMDiff.comp_contMDiffOn
      contMDiffOn_fst
  have hTv := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hT hunit
  have hprod := jointTensor0SProd_local (I := I) (p := 2) (q := 4)
    (S := S)
    (fun q : M × ℝ =>
      (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        T.toSection q.1) (unitTensor (I := I) (M := M) q.1))
    (fun q : M × ℝ =>
      (show Tensor0SSpace 3 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)).toSection q.1)
        (Y q.1)) hTv hQY
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun x : M => Tensor0SSpace 6 I x) q.1
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) q.1
          ((show Tensor0SSpace 3 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2)).toSection q.1)
            (Y q.1))
          ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            T.toSection q.1) (unitTensor (I := I) (M := M) q.1))))
      ((Set.univ : Set M) ×ˢ S) := by
    refine hprod.congr (fun q _ => ?_)
    refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun x : M => Tensor0SSpace 6 I x) q.1 z) ?_
    rw [Tensor0SSpace.rightProductContinuousLinearMap_apply]
  refine hprod'.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
    (E := fun x : M => Tensor0SSpace 6 I x) q.1 z) ?_
  let D := smoothCcTensorOfCovariantSection (I := I) (M := M) g Y
  have hmid := lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_apply (I := I) (M := M) g
    (metricPerturbationPath (I := I) g T 0 hδ hδZ q.2) D T
  have hval := congrArg
    (fun A : SmoothCcTensor g 0 6 =>
      (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
        A.toSection q.1) (unitTensor (I := I) (M := M) q.1)) hmid
  have hD : D.toSection q.1 (unitTensor (I := I) (M := M) q.1) =
      Y q.1 := smoothCcTensorOfCovariantSection_apply_unitTensor (I := I) (M := M) g Y q.1
  simp only [operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply] at hval
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_zero_apply g 2 4] at hval
  simp only [operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply] at hval
  generalize hddef : D.toSection q.1
    (unitTensor (I := I) (M := M) q.1) = d at hval
  have hd : d = Y q.1 := hddef.symm.trans hD
  rw [hd] at hval
  exact hval

noncomputable def lieCorrectionQuadraticFirstDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 6 2
    (cometricDoublePairTraceCoefficient g gm)
    (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
      (permCoeff (I := I) (M := M) g pairTracePermutation)
      (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm T))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem tensorThreeTwoProductCoefficient_smul
    (g : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    tensorThreeTwoProductCoefficient (I := I) (M := M) g (a • W) =
      a • tensorThreeTwoProductCoefficient (I := I) (M := M) g W := by
  rw [tensorThreeTwoProductCoefficient, DifferentialGeometry.Analysis.Spectral.slotExtendIter_smul]
  rw [operatorFieldComposition_smul_right]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceInsertionInnerDerivativeCoefficient_smul
    (g : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g (a • W) =
      a • connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W := by
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient, symmRaiseEndo_smul, slotInsertEndoCc_smul,
    operatorFieldComposition_smul_left]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceInsertionInnerActionCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm (a • W) =
      a • connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W := by
  rw [connectionDifferenceInsertionInnerActionCoefficient, connectionDifferenceInsertionInnerDerivativeCoefficient_smul, operatorFieldComposition_smul_left]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciQuadraticKernelDerivativeNestedTerm_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4)) :
    ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm (a • W) mid out =
      a • ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W mid out := by
  simp only [ricciQuadraticKernelDerivativeNestedTerm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticConnectionBlock, connectionDifferenceInsertionInnerActionCoefficient_smul, operatorFieldComposition_smul_right]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciQuadraticKernelDerivativeDirectTerm_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) (out : Equiv.Perm (Fin 4)) :
    ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm (a • W) out =
      a • ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W out := by
  simp only [ricciQuadraticKernelDerivativeDirectTerm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticConnectionBlock, connectionDifferenceInsertionInnerActionCoefficient_smul, operatorFieldComposition_smul_right]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciQuadraticKernelDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W := by
  simp only [ricciQuadraticKernelDerivativeCoefficient, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciQuadraticKernelSum, id_eq, ricciQuadraticKernelDerivativeNestedTerm_smul, ricciQuadraticKernelDerivativeDirectTerm_smul]
  module

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceQuadraticDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W := by
  rw [ricciConnectionDifferenceQuadraticDerivativeCoefficient, ricciQuadraticKernelDerivativeCoefficient_smul]
  rw [operatorFieldComposition_smul_right]
  rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem ricciConnectionDerivativeTransposedCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm (a • W) =
      a • RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm W := by
  rw [RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient, ricciConnectionDifferenceDerivativeTransposedCoefficient_smul, operatorFieldComposition_smul_left]
  rfl

omit [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm W := by
  simp only [ricciConnectionDifferenceDerivativeCoefficient, ricciConnectionDifferenceQuadraticDerivativeCoefficient_smul, ccTensor02Symm_smul, ricciConnectionDerivativeTransposedCoefficient_smul]
  module

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (a : ℝ)
    (W : SmoothCcTensor g 0 (s + 2)) :
    cometricRaiseSlot0Field (I := I) (M := M) g s (a • W) =
      a • cometricRaiseSlot0Field (I := I) (M := M) g s W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((a • cometricRaiseSlot0Field (I := I) (M := M) g s W).toSection x) =
      a • (cometricRaiseSlot0Field (I := I) (M := M) g s W).toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [cometricRaiseSlot0Field_toSection, cometricRaiseSlot0Field_toSection]
  rw [show ((a • W).toSection x : TensorRSSpace 0 (s + 2) I x) =
      a • W.toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [smul_apply]
  apply ContinuousLinearMap.ext
  intro om
  rw [smul_apply,
    cometricRaiseSlot0Fib_clm_apply, cometricRaiseSlot0Fib_clm_apply]
  rw [map_smul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gm W := by
  simp only [lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient, cometricRaiseSlot0Field_smul, operatorFieldComposition_smul_left, operatorFieldComposition_smul_right]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroVectorBundleDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm W := by
  simp only [lieCorrectionZeroVectorBundleDerivativeCoefficient, lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient_smul]
  module

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_smul
    (g gm gB : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB (a • W) σ =
      a • lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W σ := by
  simp only [lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient, tensorThreeTwoProductCoefficient_smul, operatorFieldComposition_smul_left,
    operatorFieldComposition_smul_right]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionDerivativeCoefficient_smul
    (g gm gB : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm gB (a • W) =
      a • lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm gB W := by
  simp only [lieCorrectionZeroMixedConnectionDerivativeCoefficient, lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_smul]
  module

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm (a • W) =
      a • lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm W := by
  rw [lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient, tensorThreeTwoProductCoefficient_smul]
  rw [operatorFieldComposition_smul_right]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionQuadraticFirstDerivativeCoefficient_smul
    (g gm : SmoothRiemannianMetric I M) (a : ℝ)
    (W : SmoothCcTensor g 0 2) :
    lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm (a • W) =
      a • lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm W := by
  simp only [lieCorrectionQuadraticFirstDerivativeCoefficient, lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_smul, operatorFieldComposition_smul_right]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionQuadraticFirstDerivativeCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := by
  let S := metricPerturbationPathDomain δ δ
  have hmid := lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hperm := JointlySmoothCcTensorFamily.const (I := I) (M := M) g (S := S)
    (permCoeff (I := I) (M := M) g pairTracePermutation)
  have hσ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hperm hmid
  have hpair := cometricDoublePairTraceCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  simpa only [S, lieCorrectionQuadraticFirstDerivativeCoefficient] using
    JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hpair hσ

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionQuadraticFirstDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M)
    (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g gm) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  let dP := covGrad (I := I) (M := M) g 0 2 P
  let X := slotExtendIter (I := I) (M := M) g 0 4 2
    (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm)
  let Y := ccOperatorFieldComp (I := I) (M := M) g 3 5 6
    (slotExtendIter (I := I) (M := M) g 3 4 2
      (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
    (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
  have hprod : operatorFieldApply (I := I) (M := M) g 3 5
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) dP =
      operatorFieldApply (I := I) (M := M) g 2 5
        (slotExtendIter (I := I) (M := M) g 0 3 2 dP) W := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      tensorThreeTwoProductCoefficient_apply (I := I) (M := M) g dP W
  have hslot : ccOperatorFieldComp (I := I) (M := M) g 2 5 6
      (slotExtendIter (I := I) (M := M) g 3 4 2
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
      (slotExtendIter (I := I) (M := M) g 0 3 2 dP) =
      slotExtendIter (I := I) (M := M) g 0 4 2
        (operatorFieldApply (I := I) (M := M) g 3 4
          (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) dP) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldComposition_slotExtendIter_two_apply (I := I) (M := M) g 0 3 4
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) dP
  have hinner : operatorFieldApply (I := I) (M := M) g 3 6 Y dP =
      operatorFieldApply (I := I) (M := M) g 2 6 X W := by
    calc
      operatorFieldApply (I := I) (M := M) g 3 6 Y dP =
          operatorFieldApply (I := I) (M := M) g 5 6
            (slotExtendIter (I := I) (M := M) g 3 4 2
            (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
            (operatorFieldApply (I := I) (M := M) g 3 5
              (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) dP) :=
        (operatorFieldApplication_assoc (I := I) (M := M) g 3 5 6 _ _ _).symm
      _ = operatorFieldApply (I := I) (M := M) g 5 6
            (slotExtendIter (I := I) (M := M) g 3 4 2
              (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
            (operatorFieldApply (I := I) (M := M) g 2 5
              (slotExtendIter (I := I) (M := M) g 0 3 2 dP) W) := by
        rw [hprod]
      _ = operatorFieldApply (I := I) (M := M) g 2 6
            (ccOperatorFieldComp (I := I) (M := M) g 2 5 6
              (slotExtendIter (I := I) (M := M) g 3 4 2
                (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
              (slotExtendIter (I := I) (M := M) g 0 3 2 dP)) W :=
        operatorFieldApplication_assoc (I := I) (M := M) g 2 5 6 _ _ _
      _ = operatorFieldApply (I := I) (M := M) g 2 6
            (slotExtendIter (I := I) (M := M) g 0 4 2
              (operatorFieldApply (I := I) (M := M) g 3 4
                (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) dP)) W := by
        rw [hslot]
      _ = operatorFieldApply (I := I) (M := M) g 2 6 X W := by
        rw [connectionDifferenceQuadraticCurvatureDerivativeCoefficient_apply (I := I) (M := M) g gm P hP htie]
  rw [lieCorrectionQuadraticZeroCoefficient, permutedSlotExtension,
    ← operatorFieldComposition_permCoeff_left,
    lieCorrectionQuadraticFirstDerivativeCoefficient]
  change operatorFieldApply (I := I) (M := M) g 2 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (ccOperatorFieldComp (I := I) (M := M) g 2 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation) X)) W =
    operatorFieldApply (I := I) (M := M) g 3 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation) Y)) dP
  calc
    _ = operatorFieldApply (I := I) (M := M) g 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (operatorFieldApply (I := I) (M := M) g 2 6
          (ccOperatorFieldComp (I := I) (M := M) g 2 6 6
            (permCoeff (I := I) (M := M) g pairTracePermutation) X) W) :=
      (operatorFieldApplication_assoc (I := I) (M := M) g 2 6 2 _ _ _).symm
    _ = operatorFieldApply (I := I) (M := M) g 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (operatorFieldApply (I := I) (M := M) g 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation)
          (operatorFieldApply (I := I) (M := M) g 2 6 X W)) := by
      congr 1
    _ = operatorFieldApply (I := I) (M := M) g 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (operatorFieldApply (I := I) (M := M) g 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation)
          (operatorFieldApply (I := I) (M := M) g 3 6 Y dP)) := by
      rw [hinner]
    _ = operatorFieldApply (I := I) (M := M) g 6 2
        (cometricDoublePairTraceCoefficient g gm)
        (operatorFieldApply (I := I) (M := M) g 3 6
          (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
            (permCoeff (I := I) (M := M) g pairTracePermutation) Y) dP) := by
      congr 1
    _ = _ :=
      operatorFieldApplication_assoc (I := I) (M := M) g 3 6 2 _ _ _

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (sq_add_sq_le_sq_add_of_nonneg)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
  (integrable_riemannianFiberNormSq_toSection)
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_nonneg
    covariantJetNormSq_reindexCoefficientInputSlots covariantJetNormSq_rsDomDomCongrSection
    covariantJetNormSq_slotExtend_le covariantJetNormSq_smul covariantJetNormSq_sub_le
    exists_covariantJetNormSq_two_operatorFieldComposition_le iteratedCovGrad
    normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo rsDomDomCongrSection
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldApplication_add_left operatorFieldApplication_smul_left
    operatorFieldApplication_smul_right operatorFieldApplication_sub_left ccOperatorFieldComp
    operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs ccTensorToHs_smul
    deTurckLieTopOrderPairingFamily metricComparisonEndomorphismField
    iteratedCovGrad_neg lieCorrectionZeroRiemann
    norm_iteratedCovGrad_domDomCongrSection permCoeff pureTrace pureTrace_toSection
    riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall slotExtend slotExtend_sub slotExtendIter
    ccTensor02Symm_eq_self)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc)
open DifferentialGeometry.Geometry.Curvature
  (connectionDifferenceFib_apply_eval connectionDifferenceSection connectionDifferenceSection_self
    connectionDifferenceSection_toSection)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

noncomputable def lowOrderZeroCoefficientPath
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
      deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
        lieDecompositionQ lieDecompositionEps s) +
    lieCorrectionZeroRiemann (I := I) (M := M) g gm

noncomputable def lowOrderFirstDerivativeCoefficientPath
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 3 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (-2 * s : ℝ) • ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm T +
    s • lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm T +
    s • lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm g T

noncomputable def affineLowOrderZeroCoefficientPath
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  lowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ s -
    lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g gm

noncomputable def affineLowOrderFirstDerivativeCoefficientPath
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 3 2 :=
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ s +
    s • lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm T

omit [SigmaCompactSpace M] in
theorem affineLowOrderZeroCoefficientPath_eq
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
    let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
    affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ s =
      lieCorrectionCurvatureZeroCoefficient (I := I) (M := M) g gm T s +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
  dsimp only
  rw [affineLowOrderZeroCoefficientPath, lowOrderZeroCoefficientPath]
  calc
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps s) +
          lieCorrectionZeroRiemann (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ s) -
        lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) =
      ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
            lieDecompositionQ lieDecompositionEps s) -
        lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s)) +
        lieCorrectionZeroRiemann (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s) := by abel
    _ = _ := by
      rw [deTurckLieCovariantDerivative_affineZero_decomposition (I := I) (M := M)
        g T hT hδ_lt hδ hδZ hs]

theorem exists_cometricCastG0_covariantJetNormSq_two_low_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 1) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  let aStar : ℕ := 2 * Module.finrank ℝ E + 10
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, F, hΛ, hF, hcast⟩ :=
    cometricCastG0_order0sup_jetL2_radiusFree
      (I := I) (M := M) g aStar hδ₀ hΛ₀0
  refine ⟨F 2, hF 2, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self
      (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  have hraw := (hcast g₁ P htie hδ_le hδ0 hδ hsup).2 2 (by
    dsimp only [aStar]
    omega)
  simpa only [covariantJetNormSq, Nat.reduceAdd] using hraw

theorem exists_reindexedCometricDoubleTrace_covariantJetNormSq_two_low_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨Kc, hKc, hc⟩ :=
    exists_cometricCastG0_covariantJetNormSq_two_low_bound (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr * Kc
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg hfr hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 3, fr *
        ‖iteratedCovGrad (I := I) g 3 1 i
          (pureTrace g g₁ 1)‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ => by
          simpa only [fr] using
            norm_iteratedCovGrad_reindexedCometricDoubleTrace_sq_le (I := I) (M := M) g g₁ i
    _ = fr * covariantJetNormSq (I := I) (M := M) g 2
        (pureTrace g g₁ 1) := by
      rw [← Finset.mul_sum]
    _ ≤ fr * (Kc *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hc g₁ P hP htie hδ_le hδ0 hδ) hfr
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

theorem exists_lieCorrectionZeroRiemann_covariantJetNormSq_two_low_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨Kl, hKl, hlive⟩ :=
    exists_reindexedCometricDoubleTrace_covariantJetNormSq_two_low_bound (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let B : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (lieCorrectionZeroRiemannLift (I := I) g)
  let K : ℝ := Ca * Kl * B
  have hB : 0 ≤ B :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
      (lieCorrectionZeroRiemannLift (I := I) g)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hKl) hB
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hLive := hlive g₁ P hP htie hδ_le hδ0 hδ
  have hApp := happ
    (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
    (lieCorrectionZeroRiemannLift (I := I) g)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) =
      covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
          (lieCorrectionZeroRiemannLift (I := I) g)) := by
        rw [lieCorrectionZeroRiemann_eq_ccOperatorFieldComp (I := I) (M := M) g g₁]
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [iteratedCovGrad_neg, norm_neg]
    _ ≤ Ca *
        covariantJetNormSq (I := I) (M := M) g 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemannLift (I := I) g) := hApp
    _ ≤ Ca * (Kl *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) * B := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLive hCa) hB
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

/-- A single curvature action controls both the size and the variation of
the zeroth order term. Both estimates hold on the same Sobolev ball. -/
theorem exists_lieCorrectionCurvatureZeroCoefficient_jet_estimates
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ K B : ℝ, 0 < ρ ∧ 0 ≤ K ∧ 0 ≤ B ∧
      (∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3)
        (hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq g 2
          (lieCorrectionCurvatureZeroCoefficient g
            (metricPerturbationPath g T 0 hδT hδZ s) T s) ≤
        K * R ^ 2) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3)
        (hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R D2 N : ℝ), 0 ≤ R → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq g 2
          (lieCorrectionCurvatureZeroCoefficient g
              (metricPerturbationPath g T 0 hδT hδZ s) T s -
            lieCorrectionCurvatureZeroCoefficient g
              (metricPerturbationPath g U 0 hδU hδZ s) U s) ≤
        (B * (1 + R) * (D2 + N)) ^ 2 := by
  obtain ⟨ρ, Cp, Bp, hρ, hCp, hBp, hop⟩ := pairTrace_h2_bounds hDim g
  obtain ⟨Cc, hCc, hcurv⟩ := exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound hDim g
  obtain ⟨Ca, hCa, hcomp, hsub⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 6 2 (Or.inr rfl)
  let L := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Cc)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hslot {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
      {T : SmoothCcTensor g 0 2} {R : ℝ} (hT : covariantJetNormSq g 2 T ≤ R ^ 2) :
      covariantJetNormSq g 2 (permutedSlotExtension g 0 4 2 pairTracePermutation
        ((-(s / 2)) • riemannCurvatureCoefficientField g T)) ≤ (L * R) ^ 2 := by
    rw [mul_pow, show L ^ 2 = _ from Real.sq_sqrt (mul_nonneg (sq_nonneg _) hCc), mul_assoc]
    exact (covariantJetNormSq_permutedSlotExtension_le g 0 4 2 2 pairTracePermutation _).trans
      (mul_le_mul_of_nonneg_left (radial_curvature_jet_le hs hCc hcurv hT) (sq_nonneg _))
  refine ⟨ρ, (Ca * Bp * L) ^ 2, Ca * L * (Cp + Bp), hρ, sq_nonneg _, by positivity, ?_, ?_⟩
  · intro T δ hδ_le hδT hδZ R hR hT2 hTn s hs
    have ht := (MetricPathCoefficient.radial_metric g T (lt_of_le_of_lt hδ_le (by norm_num))
      hδT hδZ hs).1
    have hb := hop.le _ _ ht (MetricPathCoefficient.radial_sobolev_le hs hTn)
    rw [lieCorrectionCurvatureZeroCoefficient, covariantJetNormSq_smul, neg_one_sq, one_mul,
      ← mul_pow, mul_assoc (Ca * Bp)]
    exact hcomp _ _ _ _ hBp (mul_nonneg hL hR) hb (hslot hs hT2)
  intro T U δ hδ_le hδT hδU hδZ R D2 N hR hD2 hN hT2 hTU2 hTn hUn hTUn s hs
  obtain ⟨hAD, _, hAU⟩ := MetricPathCoefficient.radial_pair_le hop
    (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδU hδZ hs hTn hUn hTUn
  have hXD := hslot hs hTU2
  rw [← riemannCurvatureCoefficientField_sub, smul_sub, permutedSlotExtension_sub] at hXD
  rw [lieCorrectionCurvatureZeroCoefficient, lieCorrectionCurvatureZeroCoefficient,
    ← smul_sub, covariantJetNormSq_smul, neg_one_sq, one_mul]
  refine (hsub _ _ _ _ _ _ _ _ (mul_nonneg hCp hN) hBp (mul_nonneg hL hR)
    (mul_nonneg hL hD2) hAD hAU (hslot hs hT2) hXD).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  let Z := (1 + R) * (D2 + N)
  have h₁ : N * R ≤ Z := by unfold Z; nlinarith [mul_nonneg hR hD2]
  have h₂ : D2 ≤ Z := by unfold Z; nlinarith [mul_nonneg hR (add_nonneg hD2 hN)]
  calc
    _ = Ca * L * (Cp * (N * R) + Bp * D2) := by ring
    _ ≤ Ca * L * (Cp * Z + Bp * Z) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₁ hCp) (mul_le_mul_of_nonneg_left h₂ hBp))
        (mul_nonneg hCa hL)
    _ = _ := by unfold Z; ring

theorem exists_affineLowOrderZeroCoefficientPath_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R D2 N : ℝ), 0 ≤ R → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδT hδZ s -
            affineLowOrderZeroCoefficientPath (I := I) (M := M) g U hδU hδZ s) ≤
        (B * (1 + R) * (D2 + N)) ^ 2 := by
  obtain ⟨ρc, _, Bc, hρc, _, hBc, _, hcurv⟩ :=
    exists_lieCorrectionCurvatureZeroCoefficient_jet_estimates hDim g
  obtain ⟨ρr, Cr, hρr, hCr, hriem⟩ :=
    exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρc ρr
  let B : ℝ := Bc + Cr
  have hρ : 0 < ρ := lt_min hρc hρr
  have hB : 0 ≤ B := add_nonneg hBc hCr
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T U hT hU δ hδ_le hδT hδU hδZ R D2 N hR hD2 hN
    hT2 hU2 hTU2 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  let Z : ℝ := (1 + R) * (D2 + N)
  have hPtie := (MetricPathCoefficient.radial_metric g T hδ_lt hδT hδZ hs).1
  have hQtie := (MetricPathCoefficient.radial_metric g U hδ_lt hδU hδZ hs).1
  have hPn := MetricPathCoefficient.radial_sobolev_le hs (hTn.trans (min_le_right _ _))
  have hQn := MetricPathCoefficient.radial_sobolev_le hs (hUn.trans (min_le_right _ _))
  have hPQn := MetricPathCoefficient.radial_sub_sobolev_le hs hTUn
  have hc : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionCurvatureZeroCoefficient (I := I) (M := M) g gmT T s -
        lieCorrectionCurvatureZeroCoefficient (I := I) (M := M) g gmU U s) ≤
      (Bc * Z) ^ 2 := by
    simpa only [gmT, gmU, Z, mul_assoc] using
      hcurv T U hδ_le hδT hδU hδZ R D2 N hR hD2 hN
        hT2 hTU2
        (hTn.trans (min_le_left _ _))
        (hUn.trans (min_le_left _ _)) hTUn hs
  have hr0 : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g gmT -
        lieCorrectionZeroRiemann (I := I) (M := M) g gmU) ≤
      (Cr * N) ^ 2 :=
    (hriem P Q gmT gmU hPtie hQtie hPn hQn).trans
      (pow_le_pow_left₀ (mul_nonneg hCr (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hPQn hCr) 2)
  have hZ : 0 ≤ Z :=
    mul_nonneg (add_nonneg (by norm_num) hR) (add_nonneg hD2 hN)
  have hNZ : N ≤ Z := by
    simp only [Z]
    nlinarith [mul_nonneg hR (add_nonneg hD2 hN)]
  have hr : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g gmT -
        lieCorrectionZeroRiemann (I := I) (M := M) g gmU) ≤
      (Cr * Z) ^ 2 :=
    hr0.trans (pow_le_pow_left₀ (mul_nonneg hCr hN)
      (mul_le_mul_of_nonneg_left hNZ hCr) 2)
  rw [affineLowOrderZeroCoefficientPath_eq (I := I) (M := M) g T hT hδ_lt hδT hδZ hs,
    affineLowOrderZeroCoefficientPath_eq (I := I) (M := M) g U hU hδ_lt hδU hδZ hs]
  rw [add_sub_add_comm, mul_assoc B, show B = Bc + Cr from rfl, add_mul]
  exact covariantJetNormSq_add_le_sq g (mul_nonneg hBc hZ) (mul_nonneg hCr hZ) hc hr

theorem exists_affineLowOrderZeroCoefficientPath_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδT hδZ s) ≤
        (B R) ^ 2 := by
  obtain ⟨ρ, Kc, _, hρ, hKc, _, hcurv, _⟩ :=
    exists_lieCorrectionCurvatureZeroCoefficient_jet_estimates hDim g
  obtain ⟨Kr, hKr, hriem⟩ :=
    exists_lieCorrectionZeroRiemann_covariantJetNormSq_two_low_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let X : ℝ → ℝ := fun R =>
    2 * (Kc * R ^ 2 + Kr * (1 + R ^ 2))
  let B : ℝ → ℝ := fun R => Real.sqrt (X R)
  have hX : ∀ R : ℝ, 0 ≤ R → 0 ≤ X R := by
    intro R hR
    have hc : 0 ≤ Kc * R ^ 2 := mul_nonneg hKc (sq_nonneg _)
    have hr : 0 ≤ Kr * (1 + R ^ 2) :=
      mul_nonneg hKr (by positivity)
    simp only [X]
    linarith
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R hR hT2 hTn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgm
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  obtain ⟨hPsymm, hPtie, hδP⟩ :=
    MetricPathCoefficient.radial_geometry g T hT hδ_lt hδT hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hc : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionCurvatureZeroCoefficient (I := I) (M := M) g gm T s) ≤ Kc * R ^ 2 := by
    rw [hgm]
    exact hcurv T hδ_le hδT hδZ R hR hT2 hTn hs
  have hr : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g gm) ≤ Kr * (1 + R ^ 2) := by
    refine (hriem gm P hPsymm hPtie hδ_le hδ0 hδP).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hP2]) hKr
  rw [affineLowOrderZeroCoefficientPath_eq (I := I) (M := M) g T hT hδ_lt hδT hδZ hs]
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
  rw [show (B R) ^ 2 = X R from Real.sq_sqrt (hX R hR)]
  simp only [X]
  linarith

omit [SigmaCompactSpace M] in
theorem lowOrderFirstDerivativeCoefficientPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ) := by
  have hR := ricciConnectionDifferenceDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T T hδ hδZ
  have hR' : JointlySmoothCcTensorFamily g 3 2 (metricPerturbationPathDomain δ δ)
    (fun t => ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := hR
  have hRN := JointlySmoothCcTensorFamily.smul g (-2 : ℝ) hR'
  have hRN' : JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (fun t => (-2 : ℝ) • ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T) := hRN
  have hRNP := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hRN'
  have hV := lieCorrectionZeroVectorBundleDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T T hδ hδZ
  have hVP := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hV
  have hA := lieCorrectionZeroMixedConnectionDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T T hδ hδZ
  have hAP := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hA
  have hsum := JointlySmoothCcTensorFamily.add (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.add (I := I) (M := M) g hRNP hVP) hAP
  refine hsum.congr (fun q _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 3 2 ℝ E)
    (E := fun x : M => TensorRSSpace 3 2 I x) q.1 z) ?_
  rw [lowOrderFirstDerivativeCoefficientPath]
  simp only [smul_smul]
  congr 2
  ring_nf

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lieCorrectionZeroRiemann_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieCorrectionZeroRiemann (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  have hLive := reindexedCometricDoubleTrace_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hPass := JointlySmoothCcTensorFamily.const (I := I) (M := M) g
    (S := metricPerturbationPathDomain δ δ)
    (lieCorrectionZeroRiemannLift (I := I) g)
  have happ := JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hLive hPass
  have happ' : JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain δ δ)
    (fun t => ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedCometricDoubleTrace (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t))
        (lieCorrectionZeroRiemannLift (I := I) g)) := happ
  have hs := JointlySmoothCcTensorFamily.smul g (-1 : ℝ) happ'
  simpa only [JointlySmoothCcTensorFamily, lieCorrectionZeroRiemann_eq_ccOperatorFieldComp,
    neg_one_smul] using hs

omit [SigmaCompactSpace M] in
theorem lowOrderZeroCoefficientPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (lowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ) := by
  have hLie : JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (fun t => lieDecomposition0 (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g T hδ hδZ t) :=
    lieDecomposition_joint (I := I) (M := M) g g T hδ hδZ
  have hR := lieCorrectionZeroRiemann_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  change JointlySmoothCcTensorFamily (I := I) g 2 2
    (metricPerturbationPathDomain δ δ)
    (fun t =>
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps t) +
      lieCorrectionZeroRiemann (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t))
  exact JointlySmoothCcTensorFamily.add (I := I) (M := M) g hLie hR

omit [SigmaCompactSpace M] in
theorem affineLowOrderZeroCoefficientPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain δ δ)
      (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ) := by
  have hL := lowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hQ := lieCorrectionQuadraticZeroCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hT hδ hδZ
  change JointlySmoothCcTensorFamily (I := I) g 2 2
    (metricPerturbationPathDomain δ δ)
    (fun t => lowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ t -
      lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t))
  exact JointlySmoothCcTensorFamily.sub (I := I) (M := M) g hL hQ

omit [SigmaCompactSpace M] in
theorem affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g 3 2
      (metricPerturbationPathDomain δ δ)
      (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ) := by
  have hL := lowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hQ := lieCorrectionQuadraticFirstDerivativeCoefficient_metricPerturbationPath_jointlySmooth (I := I) (M := M) g T hδ hδZ
  have hQP := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hQ
  change JointlySmoothCcTensorFamily (I := I) g 3 2
    (metricPerturbationPathDomain δ δ)
    (fun t => lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ t +
      t • lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) T)
  exact JointlySmoothCcTensorFamily.add (I := I) (M := M) g hL hQP

omit [SigmaCompactSpace M] in
theorem lowerScalePathIntegrand_apply_decomposition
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
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g T hδ hδZ s) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (lowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ s) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ s)
          (covGrad (I := I) (M := M) g 0 2 T) := by
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  obtain ⟨hP, htie, _⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hric := ricciConnectionDifferenceDerivativeCoefficient_apply (I := I) (M := M) g gm P T hP htie
  have hvb := lieCorrectionZeroVectorBundleDerivativeCoefficient_apply (I := I) (M := M) g gm P T hP htie
  have hamix := lieCorrectionZeroMixedConnectionDerivativeCoefficient_apply (I := I) (M := M) g gm g P T hP htie
  rw [lowerScalePathIntegrand_decomposition (I := I) (M := M) g T hT hδ_lt hδ hδZ hs]
  simp only [operatorFieldApplication_add_left, operatorFieldApplication_smul_left]
  rw [lieCorrectionZeroVectorBundle_eq_expansion (I := I) (M := M) g gm,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm g]
  rw [hric, hvb, hamix]
  rw [show covGrad (I := I) (M := M) g 0 2 P =
      s • covGrad (I := I) (M := M) g 0 2 T by
    exact covGrad_smul (I := I) (M := M) g 0 2 s T]
  simp only [operatorFieldApplication_smul_right, lowOrderZeroCoefficientPath, lowOrderFirstDerivativeCoefficientPath, gm,
    operatorFieldApplication_add_left, operatorFieldApplication_smul_left, smul_smul]
  abel

omit [SigmaCompactSpace M] in
theorem lowerScalePathIntegrand_apply_affine_decomposition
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
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g T hδ hδZ s) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ s) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ s)
          (covGrad (I := I) (M := M) g 0 2 T) := by
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g (s • T) x u v := by
    intro x u v
    rw [← show convexPerturbation (I := I) g T 0 s = s • T by
      simp only [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hδ hδZ
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs) x u v
  have hsT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (s • T) x u v =
        ccTensorBilin (I := I) g (s • T) x v u := by
    intro x u v
    simp only [ccTensorBilin_apply, ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [ccTensorBilin_apply] using hT x u v
  have hq := lieCorrectionQuadraticFirstDerivativeCoefficient_apply (I := I) (M := M) g gm (s • T) T hsT htie
  have hqT : operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionQuadraticZeroCoefficient (I := I) (M := M) g gm) T =
      s • operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm T)
          (covGrad (I := I) (M := M) g 0 2 T) := by
    rw [hq]
    rw [show covGrad (I := I) (M := M) g 0 2 (s • T) =
        s • covGrad (I := I) (M := M) g 0 2 T by
      exact covGrad_smul (I := I) (M := M) g 0 2 s T]
    simp only [operatorFieldApplication_smul_right]
  rw [lowerScalePathIntegrand_apply_decomposition (I := I) (M := M) g T hT hδ_lt hδ hδZ hs]
  simp only [affineLowOrderZeroCoefficientPath, affineLowOrderFirstDerivativeCoefficientPath, operatorFieldApplication_sub_left, operatorFieldApplication_add_left,
    operatorFieldApplication_smul_left]
  rw [hqT]
  abel

noncomputable def lowOrderZeroCoefficientPathIntegral
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (lowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (lowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hδ hδZ)

noncomputable def lowOrderFirstDerivativeCoefficientPathIntegral
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 3 2
    (lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (lowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδ hδZ)

noncomputable def affineLowOrderZeroCoefficientPathIntegral
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hT hδ hδZ)

noncomputable def affineLowOrderZeroCoefficientPathIntegralDifference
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
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (fun s =>
      affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδT hδZ s -
        affineLowOrderZeroCoefficientPath (I := I) (M := M) g U hδU hδZ s)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hT hδT hδZ)
      (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g U hU hδU hδZ))

omit [SigmaCompactSpace M] in
theorem lowOrderZeroCoefficientPathIntegral_sub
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
        (0 : SmoothCcTensor g 0 2)) δ) :
    affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M) g T hT hδ_lt hδT hδZ -
        affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M) g U hU hδ_lt hδU hδZ =
      affineLowOrderZeroCoefficientPathIntegralDifference (I := I) (M := M)
        g T U hT hU hδ_lt hδT hδU hδZ := by
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  exact pathIntegralCoeffField_sub g
    (Φ := affineLowOrderZeroCoefficientPath g T hδT hδZ)
    (Ψ := affineLowOrderZeroCoefficientPath g U hδU hδZ)
    metricPerturbationPathDomain_isOpen hSI
    (affineLowOrderZeroCoefficientPath_jointlySmooth g T hT hδT hδZ)
    (affineLowOrderZeroCoefficientPath_jointlySmooth g U hU hδU hδZ)

theorem exists_affineLowOrderZeroCoefficientPathIntegral_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R D2 N : ℝ), 0 ≤ R → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M) g T hT
              (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ -
            affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M) g U hU
              (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ) ≤
        (B * (1 + R) * (D2 + N)) ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hpoint⟩ :=
    exists_affineLowOrderZeroCoefficientPath_pairing_secondOrder_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T U hT hU δ hδ_le hδT hδU hδZ R D2 N hR hD2 hN
    hT2 hU2 hTU2 hTn hUn hTUn
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let Φ : ℝ → SmoothCcTensor g 2 2 := fun s =>
    affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδT hδZ s -
      affineLowOrderZeroCoefficientPath (I := I) (M := M) g U hδU hδZ s
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint : JointlySmoothCcTensorFamily (I := I) g 2 2 S Φ := by
    dsimp only [S, Φ]
    exact JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hT hδT hδZ)
      (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g U hU hδU hδZ)
  have hBtot : 0 ≤ B * (1 + R) * (D2 + N) :=
    mul_nonneg (mul_nonneg hB (add_nonneg (by norm_num) hR))
      (add_nonneg hD2 hN)
  have hpath := pathIntegralCoeffField_jetL2_le g 2 2 (Finset.range (2 + 1))
    Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (fun s hs => by
      simpa only [Φ, covariantJetNormSq, Nat.reduceAdd] using
        hpoint T U hT hU hδ_le hδT hδU hδZ R D2 N
          hR hD2 hN hT2 hU2 hTU2 hTn hUn hTUn hs)
  rw [lowOrderZeroCoefficientPathIntegral_sub (I := I) (M := M)
    g T U hT hU hδ_lt hδT hδU hδZ]
  simpa only [affineLowOrderZeroCoefficientPathIntegralDifference, Φ, S, covariantJetNormSq, Nat.reduceAdd] using hpath

theorem exists_affineLowOrderZeroCoefficientPathIntegral_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M) g T hT
            (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ) ≤
        (B R) ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hpoint⟩ :=
    exists_affineLowOrderZeroCoefficientPath_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R hR hT2 hTn
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hpath := pathIntegralCoeffField_jetL2_le g 2 2 (Finset.range (2 + 1))
    (affineLowOrderZeroCoefficientPath (I := I) (M := M) g T hδT hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen hSI
    (affineLowOrderZeroCoefficientPath_jointlySmooth (I := I) (M := M) g T hT hδT hδZ)
    (B := (B R) ^ 2)
    (fun s hs => by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using
        hpoint T hT hδ_le hδ0 hδT hδZ R hR hT2 hTn hs)
  simpa only [affineLowOrderZeroCoefficientPathIntegral, covariantJetNormSq, Nat.reduceAdd] using hpath

theorem exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    connSec_sub_tame (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let B : ℝ → ℝ := fun R => C0 0 + C1 0 * R
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact add_nonneg (hC0 0 (by norm_num))
      (mul_nonneg (hC1 0 (by norm_num)) hR)
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hzeroSymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have h02 :
      covariantJetNormSq (I := I) (M := M) g 2
          (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • T by simp, covariantJetNormSq_smul]
    norm_num
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g -
            connectionDifferenceSection (I := I) g g) ≤
        (C0 0 * A + C1 0 * R + C1 0 * A * R) ^ 2 :=
    hpair gm g T (0 : SmoothCcTensor g 0 2) hT hzeroSymm
      htie hzeroTie hδ_le hδ0 hδT hδ_le hδ0 hδZ
      0 A R A (by norm_num) hA hR hA h02 hT3
      (by simpa only [sub_zero] using hT2)
      (by simpa only [sub_zero] using hT3)
  rw [connectionDifferenceSection_self (I := I) (M := M) g, sub_zero] at hraw
  have hc0 : 0 ≤ C0 0 := hC0 0 (by norm_num)
  have hc1 : 0 ≤ C1 0 := hC1 0 (by norm_num)
  have hold : 0 ≤ C0 0 * A + C1 0 * R + C1 0 * A * R :=
    add_nonneg (add_nonneg (mul_nonneg hc0 hA) (mul_nonneg hc1 hR))
      (mul_nonneg (mul_nonneg hc1 hA) hR)
  have hlin :
      C0 0 * A + C1 0 * R + C1 0 * A * R ≤
        B R * (1 + A) := by
    dsimp only [B]
    nlinarith [mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 1),
      mul_nonneg hc1 hR]
  exact hraw.trans (pow_le_pow_left₀ hold hlin 2)

theorem exists_connectionDifferenceInsertionInnerDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ := exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hs := hsec gm T hT htie hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gm,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (connectionDifferenceSection (I := I) gm g)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _
    _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) := by rw [hDim]; norm_num
    _ ≤ 3 * (C R * (1 + A)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ (B R * (1 + A)) ^ 2 := by
      simp only [B]
      nlinarith [sq_nonneg (C R * (1 + A))]

theorem exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContravariantInsertionField (I := I) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ := exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  have hs := hsec gm T hT htie hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gm,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 2 3
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gm g))) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 2
            (connectionDifferenceSection (I := I) gm g)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 3 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceSection (I := I) gm g)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (Nat.cast_nonneg _)
    _ = 9 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gm g) := by
      rw [hDim]
      ring
    _ ≤ 9 * (C R * (1 + A)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (B R * (1 + A)) ^ 2 := by simp only [B]; ring

theorem exists_metricComparisonSlotInsertion_covariantJetNormSq_two_low_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨K₀, hK₀, hsharp⟩ :=
    DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ s * K₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr s) hK₀
  refine ⟨K, hK, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
      fr ^ s * covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) := by
      simpa only [fr] using covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g s 2
        (metricComparisonEndomorphismField (I := I) (M := M) g gm)
    _ = fr ^ s * covariantJetNormSq (I := I) (M := M) g 2
        (sharpFlatEndoCc (I := I) g gm) := by
      rw [DifferentialGeometry.Analysis.Spectral.sharpFlatEndoCc_eq_slotInsert g gm]
    _ ≤ fr ^ s * (K₀ *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hsharp gm P hP htie hδ_le hδ0 hδ) (pow_nonneg hfr s)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

theorem exists_connectionDifferenceInsertionInnerActionCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W) ≤
        (B * R) ^ 2 := by
  obtain ⟨ρ, _, Cc, hρ, _, hCc, _, hconn⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨Ci, hCi, hi⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  obtain ⟨Ca, hCa, ha⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g (finRotate 3))
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := Ca * Ci * fr ^ 2 * JP * Cc ^ 2
  let B : ℝ := Real.sqrt K
  have hJP : 0 ≤ JP := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = K := by
    simpa only [B] using Real.sq_sqrt hK
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gm P W hP hW htie R hR hW2 hPn
  have hins := covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 2 2 W
  have hone :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W) ≤
        Ci * (fr ^ 2 * R ^ 2) * JP := by
    rw [connectionDifferenceInsertionInnerDerivativeCoefficient]
    have hraw := hi
      (slotInsertEndoCc (I := I) (M := M) g 2
        (symmRaiseEndo (I := I) (M := M) g W))
      (permCoeff (I := I) (M := M) g (finRotate 3))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
            (slotInsertEndoCc (I := I) (M := M) g 2
              (symmRaiseEndo (I := I) (M := M) g W))
            (permCoeff (I := I) (M := M) g (finRotate 3))) ≤
        Ci * covariantJetNormSq (I := I) (M := M) g 2
            (slotInsertEndoCc (I := I) (M := M) g 2
              (symmRaiseEndo (I := I) (M := M) g W)) * JP := by
          simpa only [JP] using hraw
      _ ≤ Ci * (fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 W) * JP :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hins hCi) hJP
      _ ≤ Ci * (fr ^ 2 * R ^ 2) * JP :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hW2 (pow_nonneg hfr 2)) hCi) hJP
  have hc := hconn P gm htie hPn
  rw [connectionDifferenceInsertionInnerActionCoefficient]
  have hraw := ha
    (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
    (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W) *
        covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) := hraw
    _ ≤ Ca * (Ci * (fr ^ 2 * R ^ 2) * JP) * Cc ^ 2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hone hCa) hc
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCa
          (mul_nonneg
            (mul_nonneg hCi
              (mul_nonneg (pow_nonneg hfr 2) (sq_nonneg R))) hJP))
    _ = K * R ^ 2 := by simp only [K]; ring
    _ = (B * R) ^ 2 := by rw [mul_pow, hBsq]

theorem exists_ricciQuadraticKernelDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨Cc, hCc, hcapp⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 4
  obtain ⟨Bo, hBo, hout⟩ := exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρ, Bi, hρ, hBi, hinn⟩ := exists_connectionDifferenceInsertionInnerActionCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let L : ℝ → ℝ := fun R => 36 * (Cc * Bo R ^ 2 * (Bi * R) ^ 2)
  have hL (R : ℝ) : 0 ≤ L R := by unfold L; positivity
  refine ⟨ρ, fun R => Real.sqrt (L R), hρ, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gm P W hP hW htie δ hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  let Q : ℝ := Cc * (Bo R * (1 + A)) ^ 2 * (Bi * R) ^ 2
  have hO := hout gm P hP htie hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3
  have hI := hinn gm P W hP hW htie R hR hW2 hPn
  have hblk (pm : Equiv.Perm (Fin 4)) (Z : SmoothCcTensor g 3 3)
      (hZ : covariantJetNormSq g 2 Z ≤ (Bi * R) ^ 2) :
      covariantJetNormSq g 2 (ricciQuadraticConnectionBlock g gm pm Z) ≤ Q := by
    rw [ricciQuadraticConnectionBlock, covariantJetNormSq_comp_permCoeff]
    refine (hcapp _ Z).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hO hCc) hZ
      (covariantJetNormSq_nonneg g Z) (mul_nonneg hCc (sq_nonneg _))
  unfold ricciQuadraticKernelDerivativeCoefficient
  refine le_trans (b := 36 * Q) ?_ ?_
  · refine ricciQuadraticKernelSum_le (fun X : SmoothCcTensor g 3 4 => covariantJetNormSq g 2 X)
      _ _ _ Q (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sum_le_card_mul_sum
        g 2 Finset.univ) (fun _ => rfl) ?_ ?_
    · intro mid out
      unfold ricciQuadraticKernelDerivativeNestedTerm
      apply hblk
      rw [covariantJetNormSq_comp_permCoeff]
      exact hI
    · exact fun out => hblk out _ hI
  · rw [mul_pow, Real.sq_sqrt (hL R)]
    simp only [Q, L]
    exact le_of_eq (by ring)

theorem exists_ricciConnectionDifferenceQuadraticDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρk, Bk, hρk, hBk, hker⟩ :=
    exists_ricciQuadraticKernelDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρt, _, Bt, hρt, _, hBt, _, htrace⟩ := ricciFourTrace_h2_bounds hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let ρ : ℝ := min ρk ρt
  let L : ℝ → ℝ := fun R => Ca * Bt ^ 2 * Bk R ^ 2
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hρ : 0 < ρ := lt_min hρk hρt
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg hCa (sq_nonneg Bt)) (sq_nonneg (Bk R))
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P W hP hW htie δ hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  have hPnk : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρk := hPn.trans (min_le_left _ _)
  have hPnt : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρt := hPn.trans (min_le_right _ _)
  have hk := hker gm P W hP hW htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPnk
  have ht := htrace P gm htie hPnt
  rw [ricciConnectionDifferenceQuadraticDerivativeCoefficient]
  have hraw := happ
    (ricciCometricFourTraceCastG0 (I := I) g gm)
    (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W)
  refine hraw.trans ?_
  calc
    Ca * covariantJetNormSq (I := I) (M := M) g 2
          (ricciCometricFourTraceCastG0 (I := I) g gm) *
        covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W) ≤
      Ca * Bt ^ 2 * (Bk R * (1 + A)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht hCa) hk
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa (sq_nonneg Bt))
    _ = L R * (1 + A) ^ 2 := by simp only [L]; ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm
    _ ≤ (B R * (1 + A)) ^ 2 := le_rfl

theorem exists_ricciConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρ, Ba, hρ, hBa, haa⟩ := exists_ricciConnectionDifferenceQuadraticDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hda⟩ :=
    exists_ricciConnectionDerivativeTransposedCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let L : ℝ → ℝ := fun R => 2 * (Ba R ^ 2 + Bd R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (Ba R)) (sq_nonneg (Bd R)))
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P W hP hW htie δ hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  have hsymm : ccTensor02Symm (I := I) (M := M) g W = W :=
    ccTensor02Symm_eq_self
      (I := I) (M := M) g W hW
  have hW2' : covariantJetNormSq (I := I) (M := M) g 2
      (ccTensor02Symm (I := I) (M := M) g W) ≤ R ^ 2 := by
    simpa only [hsymm] using hW2
  have ha := haa gm P W hP hW htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  have hd := hda gm P (ccTensor02Symm (I := I) (M := M) g W)
    hP htie hδ_le hδ0 hδP R A hR hA hP2 hP3 hW2'
  rw [ricciConnectionDifferenceDerivativeCoefficient]
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W) +
        covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm
            (ccTensor02Symm (I := I) (M := M) g W))) ≤
      2 * ((Ba R * (1 + A)) ^ 2 + (Bd R * (1 + A)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hd) (by norm_num)
    _ = L R * (1 + A) ^ 2 := by simp only [L]; ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_zero_sub
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_sub,
    cometricRaiseSlot0Field_toSection]
  rfl

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_nonneg covariantJetNormSq_smul
    covariantJetNormSq_rsDomDomCongrSection covariantJetNormSq_slotExtend_le
    exists_covariantJetNormSq_two_operatorFieldComposition_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev (metricConnectionDifferenceLoweredCoefficient)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs
    ccTensorToHs_smul metricComparisonEndomorphismField permCoeff slotExtend slotExtend_sub slotExtendIter
    ccTensor02Symm_eq_self)
open DifferentialGeometry.Geometry.Connection
  (slotInsertEndoCc slotInsertEndoCc_add)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

private lemma weighted_three_term_le_product_sum
    (l0 l1 D3 D2 A N : ℝ)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hD3 : 0 ≤ D3)
    (hD2 : 0 ≤ D2) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    l0 * D3 + l1 * D2 + l1 * A * D2 ≤
      (l0 + l1) * (D3 + D2 + A * D2 + N) := by
  nlinarith only [mul_nonneg hl0 hD2,
    mul_nonneg hl0 (mul_nonneg hA hD2), mul_nonneg hl0 hN,
    mul_nonneg hl1 hD3, mul_nonneg hl1 hN]

private lemma mul_le_mul_one_add
    (l A D : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    l * D ≤ l * (1 + A) * D := by
  calc
    l * D = (l * 1) * D := by ring
    _ ≤ (l * (1 + A)) * D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA) hl) hD

private lemma add_le_four_term_sum
    (D3 D2 A N : ℝ) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2) (hA : 0 ≤ A) :
    D2 + N ≤ D3 + D2 + A * D2 + N := by
  nlinarith only [hD3, mul_nonneg hA hD2]

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

theorem exists_lieCorrectionZeroVectorBundleDerivativeCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρt, hρt, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨_, Ct, _, hCt, _, htrace⟩ := traceBounds 1
  obtain ⟨ρc, _, Cc, hρc, _, hCc, _, hconn⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨Bm, hBm, hmcd⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨Kr, hKr, hriem⟩ :=
    exists_reindexedCometricDoubleTrace_covariantJetNormSq_two_low_bound (I := I) (M := M) g
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨C0, hC0, happ0⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 1
  obtain ⟨C1, hC1, happ1⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 1 1
  obtain ⟨C2, hC2, happ2⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 1 4
  obtain ⟨C3, hC3, happ3⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let ρ : ℝ := min ρt ρc
  let fr : ℝ := Module.finrank ℝ E
  let Z0 : ℝ := C0 * Ct ^ 2 * Cc ^ 2
  let Z1 : ℝ → ℝ := fun R => C1 * R ^ 2 * Z0
  let Z2 : ℝ → ℝ := fun R => C2 * (fr * Bm R ^ 2) * Z1 R
  let Zr : ℝ → ℝ := fun R => Kr * (1 + R ^ 2)
  let L : ℝ → ℝ := fun R => 4 * C3 * Zr R * Z2 R
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hρ : 0 < ρ := lt_min hρt hρc
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z0 :=
    mul_nonneg (mul_nonneg hC0 (sq_nonneg Ct)) (sq_nonneg Cc)
  have hZ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC1 (sq_nonneg R)) hZ0
  have hZ2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z2 R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg hC2 (mul_nonneg hfr (sq_nonneg (Bm R))))
      (hZ1 R hR)
  have hZr : ∀ R : ℝ, 0 ≤ R → 0 ≤ Zr R := by
    intro R hR
    exact mul_nonneg hKr (add_nonneg (by norm_num) (sq_nonneg R))
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC3) (hZr R hR))
      (hZ2 R hR)
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P W hP htie δ hδ_le hδ0 hδP
    R A hR hA hP2 hP3 hW2 hPn
  let S : ℝ := (1 + A) ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have hPnt : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρt := hPn.trans (min_le_left _ _)
  have hPnc : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρc := hPn.trans (min_le_right _ _)
  have htr : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gm 1 (Equiv.refl _)) ≤ Ct ^ 2 := by
    rw [covariantJetNormSq_reindexedPureTrace]
    exact htrace P gm htie hPnt
  have hc : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) ≤ Cc ^ 2 :=
    hconn P gm htie hPnc
  have hz0 : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 1
        (reindexedPureTrace g gm 1 (Equiv.refl _))
        (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) ≤ Z0 := by
    refine (happ0 _ _).trans ?_
    simpa only [Z0] using
      mul_le_mul (mul_le_mul_of_nonneg_left htr hC0) hc
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hC0 (sq_nonneg Ct))
  have hw : covariantJetNormSq (I := I) (M := M) g 2
      (cometricRaiseSlot0Field (I := I) (M := M) g 0 W) ≤ R ^ 2 := by
    rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 0 2 W]
    exact hW2
  have hz1 : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 1 1
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W)
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 1
          (reindexedPureTrace g gm 1 (Equiv.refl _))
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))) ≤ Z1 R := by
    refine (happ1 _ _).trans ?_
    simpa only [Z1] using
      mul_le_mul (mul_le_mul_of_nonneg_left hw hC1) hz0
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hC1 (sq_nonneg R))
  have hm0 : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) ≤
        Bm R ^ 2 * S := by
    calc
      _ ≤ (Bm R * (1 + A)) ^ 2 :=
        hmcd gm P hP htie hδ_le hδ0 hδP
          R A hR hA hP2 hP3
      _ = Bm R ^ 2 * S := by simp only [S]; ring
  have hvm : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm) ≤
        fr * Bm R ^ 2 * S := by
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gm).trans ?_
    calc
      (Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) ≤
        fr * (Bm R ^ 2 * S) :=
          mul_le_mul_of_nonneg_left hm0 hfr
      _ = fr * Bm R ^ 2 * S := by ring
  have hz2 : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 1 4
        (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm)
        (ccOperatorFieldComp (I := I) (M := M) g 3 1 1
          (cometricRaiseSlot0Field (I := I) (M := M) g 0 W)
          (ccOperatorFieldComp (I := I) (M := M) g 3 3 1
            (reindexedPureTrace g gm 1 (Equiv.refl _))
            (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)))) ≤
        Z2 R * S := by
    refine (happ2 _ _).trans ?_
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left hvm hC2) hz1
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hC2
        (mul_nonneg (mul_nonneg hfr (sq_nonneg (Bm R))) hS))
    refine hmul.trans_eq ?_
    simp only [Z2]
    ring
  have hr : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedCometricDoubleTrace (I := I) (M := M) g gm) ≤ Zr R := by
    refine (hriem gm P hP htie hδ_le hδ0 hδP).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hP2) hKr
  have hcore : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        C3 * Zr R * (Z2 R * S) := by
    rw [lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient]
    refine (happ3 _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr hC3) hz2
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hC3 (hZr R hR))
  rw [lieCorrectionZeroVectorBundleDerivativeCoefficient, covariantJetNormSq_smul]
  norm_num
  refine (mul_le_mul_of_nonneg_left hcore (by norm_num)).trans ?_
  calc
    4 * (C3 * Zr R * (Z2 R * S)) = L R * S := by
      simp only [L]
      ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [S, mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm
    _ ≤ (B R * (1 + A)) ^ 2 := le_rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_tensorThreeTwoProductCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 2
          (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2 W := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 5 5
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g tensorThreeTwoBlockPermutation)
  let fr : ℝ := Module.finrank ℝ E
  let C : ℝ := Ca * J * fr ^ 3
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg hCa hJ) (pow_nonneg hfr 3)
  refine ⟨C, hC, ?_⟩
  intro W
  rw [tensorThreeTwoProductCoefficient]
  refine (happ _ _).trans ?_
  have hs := DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotExtendIter_le (m := 2) g 0 2 3 W
  have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg hCa hJ)
  refine hmul.trans_eq ?_
  simp only [J, fr, C]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorThreeTwoProductCoefficient_sub
    (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) :
    tensorThreeTwoProductCoefficient (I := I) (M := M) g (A - B) =
      tensorThreeTwoProductCoefficient (I := I) (M := M) g A -
        tensorThreeTwoProductCoefficient (I := I) (M := M) g B := by
  rw [tensorThreeTwoProductCoefficient, tensorThreeTwoProductCoefficient, tensorThreeTwoProductCoefficient, ← operatorFieldComposition_sub_right,
    ← DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub]

theorem exists_lieCorrectionZeroMixedConnectionDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm g W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρ, hρ, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨_, Ct2, _, hCt2, _, htrace2⟩ := traceBounds 2
  obtain ⟨_, Ct3, _, hCt3, _, htrace3⟩ := traceBounds 3
  obtain ⟨_, Ct4, _, hCt4, _, htrace4⟩ := traceBounds 4
  obtain ⟨Bm, hBm, hmcd⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨Cp, hCp, hprod⟩ := exists_tensorThreeTwoProductCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨C0, hC0, happ0⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 5
  obtain ⟨C1, hC1, happ1⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 5 3
  obtain ⟨C2, hC2, happ2⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 6
  obtain ⟨C3, hC3, happ3⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 6 4
  obtain ⟨C4, hC4, happ4⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let fr : ℝ := Module.finrank ℝ E
  let Jm : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
  let Zp : ℝ → ℝ := fun R => Cp * R ^ 2
  let Z0 : ℝ → ℝ := fun R => C0 * Zp R * Jm
  let Z1 : ℝ → ℝ := fun R => C1 * Ct3 ^ 2 * Z0 R
  let Zm : ℝ → ℝ := fun R => fr ^ 3 * Bm R ^ 2
  let Z2 : ℝ → ℝ := fun R => C2 * Zm R * Z1 R
  let Z3 : ℝ → ℝ := fun R => C3 * Ct4 ^ 2 * Z2 R
  let Q : ℝ → ℝ := fun R => C4 * Ct2 ^ 2 * Z3 R
  let L : ℝ → ℝ := fun R => 16 * Q R
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hJm : 0 ≤ Jm := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hZp : ∀ R : ℝ, 0 ≤ R → 0 ≤ Zp R := by
    intro R hR
    exact mul_nonneg hCp (sq_nonneg R)
  have hZ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC0 (hZp R hR)) hJm
  have hZ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC1 (sq_nonneg Ct3)) (hZ0 R hR)
  have hZm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Zm R := by
    intro R hR
    exact mul_nonneg (pow_nonneg hfr 3) (sq_nonneg (Bm R))
  have hZ2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z2 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC2 (hZm R hR)) (hZ1 R hR)
  have hZ3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z3 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC3 (sq_nonneg Ct4)) (hZ2 R hR)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC4 (sq_nonneg Ct2)) (hZ3 R hR)
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (by norm_num) (hQ R hR)
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P W hP htie δ hδ_le hδ0 hδP
    R A hR hA hP2 hP3 hW2 hPn
  let S : ℝ := (1 + A) ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have hPn2 : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρ := hPn
  have hPn3 : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρ :=
    hPn
  have hPn4 : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) P‖ ≤ ρ :=
    hPn
  have ht2 : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gm 2 σ) ≤ Ct2 ^ 2 := by
    intro σ
    rw [covariantJetNormSq_reindexedPureTrace]
    exact htrace2 P gm htie hPn2
  have ht3 : ∀ σ : Equiv.Perm (Fin 5),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gm 3 σ) ≤ Ct3 ^ 2 := by
    intro σ
    rw [covariantJetNormSq_reindexedPureTrace]
    exact htrace3 P gm htie hPn3
  have ht4 : ∀ σ : Equiv.Perm (Fin 6),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gm 4 σ) ≤ Ct4 ^ 2 := by
    intro σ
    rw [covariantJetNormSq_reindexedPureTrace]
    exact htrace4 P gm htie hPn4
  have hp : covariantJetNormSq (I := I) (M := M) g 2
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) ≤ Zp R := by
    refine (hprod W).trans ?_
    exact mul_le_mul_of_nonneg_left hW2 hCp
  have hm0 : covariantJetNormSq (I := I) (M := M) g 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) ≤
        Bm R ^ 2 * S := by
    calc
      _ ≤ (Bm R * (1 + A)) ^ 2 :=
        hmcd gm P hP htie hδ_le hδ0 hδP
          R A hR hA hP2 hP3
      _ = Bm R ^ 2 * S := by simp only [S]; ring
  have hms : covariantJetNormSq (I := I) (M := M) g 2
      (slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)) ≤
        Zm R * S := by
    refine (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotExtendIter_le (m := 2) g 0 3 3 _).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hm0 (pow_nonneg hfr 3)
    refine hmul.trans_eq ?_
    simp only [Zm, fr]
    ring
  have hhalf : ∀ σlast : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm g W σlast) ≤
        Q R * S := by
    intro σlast
    let X0 : SmoothCcTensor g 3 5 :=
      ccOperatorFieldComp (I := I) (M := M) g 3 3 5
        (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
        (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
    let X1 : SmoothCcTensor g 3 3 :=
      ccOperatorFieldComp (I := I) (M := M) g 3 5 3
        (reindexedPureTrace g gm 3
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) X0
    let X2 : SmoothCcTensor g 3 6 :=
      ccOperatorFieldComp (I := I) (M := M) g 3 3 6
        (slotExtendIter (I := I) (M := M) g 0 3 3
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)) X1
    let X3 : SmoothCcTensor g 3 4 :=
      ccOperatorFieldComp (I := I) (M := M) g 3 6 4
        (reindexedPureTrace g gm 4
          DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) X2
    let X4 : SmoothCcTensor g 3 2 :=
      ccOperatorFieldComp (I := I) (M := M) g 3 4 2
        (reindexedPureTrace g gm 2 σlast) X3
    have hx0 : covariantJetNormSq (I := I) (M := M) g 2 X0 ≤ Z0 R := by
      dsimp only [X0]
      refine (happ0 _ _).trans ?_
      simpa only [Z0, Jm] using
        mul_le_mul (mul_le_mul_of_nonneg_left hp hC0) le_rfl
          hJm (mul_nonneg hC0 (hZp R hR))
    have hx1 : covariantJetNormSq (I := I) (M := M) g 2 X1 ≤ Z1 R := by
      dsimp only [X1]
      refine (happ1 _ _).trans ?_
      simpa only [Z1] using
        mul_le_mul (mul_le_mul_of_nonneg_left
          (ht3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) hC1) hx0
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X0)
          (mul_nonneg hC1 (sq_nonneg Ct3))
    have hx2 : covariantJetNormSq (I := I) (M := M) g 2 X2 ≤ Z2 R * S := by
      dsimp only [X2]
      refine (happ2 _ _).trans ?_
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left hms hC2) hx1
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X1)
        (mul_nonneg hC2 (mul_nonneg (hZm R hR) hS))
      refine hmul.trans_eq ?_
      simp only [Z2]
      ring
    have hx3 : covariantJetNormSq (I := I) (M := M) g 2 X3 ≤ Z3 R * S := by
      dsimp only [X3]
      refine (happ3 _ _).trans ?_
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left
          (ht4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) hC3) hx2
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X2)
        (mul_nonneg hC3 (sq_nonneg Ct4))
      refine hmul.trans_eq ?_
      simp only [Z3]
      ring
    have hx4 : covariantJetNormSq (I := I) (M := M) g 2 X4 ≤ Q R * S := by
      dsimp only [X4]
      refine (happ4 _ _).trans ?_
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left (ht2 σlast) hC4) hx3
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X3)
        (mul_nonneg hC4 (sq_nonneg Ct2))
      refine hmul.trans_eq ?_
      simp only [Q]
      ring
    simpa only [lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient, X0, X1, X2, X3, X4] using hx4
  let Y0 := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm g W
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let Y1 := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm g W
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hy0 : covariantJetNormSq (I := I) (M := M) g 2 Y0 ≤ Q R * S :=
    hhalf DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have hy1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Q R * S :=
    hhalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 2 Y0 Y1
  have hsum : covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤
      4 * (Q R * S) := by linarith
  rw [lieCorrectionZeroMixedConnectionDerivativeCoefficient, covariantJetNormSq_smul]
  norm_num
  change 4 * covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤ _
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
  calc
    4 * (4 * (Q R * S)) = L R * S := by simp only [L]; ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [S, mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm
    _ ≤ (B R * (1 + A)) ^ 2 := le_rfl

theorem exists_rotatedConnectionDifferenceLowOrderOperator_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (P : SmoothCcTensor g 0 2)
        (gm : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (permCoeff (I := I) (M := M) g (finRotate 3))
              (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) ≤
          B ^ 2 := by
  obtain ⟨ρ, _, Cc, hρ, _, hCc, _, hconn⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨C0, hC0, happ0⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g (finRotate 3))
  let L : ℝ := C0 * J * Cc ^ 2
  let B : ℝ := Real.sqrt L
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hC0 hJ) (sq_nonneg Cc)
  refine ⟨ρ, B, hρ, Real.sqrt_nonneg _, ?_⟩
  intro P gm htie hPn
  have hc : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) ≤ Cc ^ 2 :=
    hconn P gm htie hPn
  refine (happ0 _ _).trans ?_
  rw [show B ^ 2 = L by simpa only [B] using Real.sq_sqrt hL]
  simpa only [L, J] using
    mul_le_mul (le_refl (C0 * J)) hc
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hC0 hJ)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem metricComparisonSlotInsertion_eq
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) gm g) =
      slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g g) +
        slotInsertEndoCc (I := I) (M := M) g 2
          (symmRaiseEndo (I := I) (M := M) g P) := by
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hrev := DifferentialGeometry.Analysis.Sobolev.metricComparisonEndomorphismField_sub_reverse
    g gm g P (0 : SmoothCcTensor g 0 2) htie hzero
  rw [sub_zero] at hrev
  have hfull :
      metricComparisonEndomorphismField (I := I) (M := M) gm g =
        metricComparisonEndomorphismField (I := I) (M := M) g g +
          symmRaiseEndo (I := I) (M := M) g P := by
    calc
      _ = symmRaiseEndo (I := I) (M := M) g P +
          metricComparisonEndomorphismField (I := I) (M := M) g g :=
        sub_eq_iff_eq_add.mp hrev
      _ = _ := add_comm _ _
  rw [hfull, slotInsertEndoCc_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_metricComparisonSlotInsertion_covariantJetNormSq_two_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤ B R ^ 2 := by
  let F₀ : SmoothCcTensor g 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J₀ : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₀
  let fr : ℝ := Module.finrank ℝ E
  let L : ℝ → ℝ := fun R => 2 * (J₀ + fr ^ 2 * R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hJ₀ : 0 ≤ J₀ := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hL : ∀ R : ℝ, 0 ≤ L R := by
    intro R
    exact mul_nonneg (by norm_num)
      (add_nonneg hJ₀ (mul_nonneg (pow_nonneg hfr 2) (sq_nonneg R)))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hR hP2
  have hpert :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 2
            (symmRaiseEndo (I := I) (M := M) g P)) ≤
        fr ^ 2 * R ^ 2 := by
    refine (covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 2 2 P).trans ?_
    exact mul_le_mul_of_nonneg_left hP2 (pow_nonneg hfr 2)
  rw [metricComparisonSlotInsertion_eq (I := I) (M := M) g gm P htie]
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 F₀
    (slotInsertEndoCc (I := I) (M := M) g 2
      (symmRaiseEndo (I := I) (M := M) g P))).trans ?_
  rw [show B R ^ 2 = L R by
    simpa only [B] using Real.sq_sqrt (hL R)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hpert) (by norm_num)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem connectionDifferenceMetricLoweringCoefficient_eq
    (g gm : SmoothRiemannianMetric I M) :
    connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gm =
      ccOperatorFieldComp (I := I) (M := M) g 3 3 3
        (slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) gm g))
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (permCoeff (I := I) (M := M) g (finRotate 3))
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem exists_connectionDifferenceMetricLoweringCoefficient_product_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (X Y : ℝ),
        0 ≤ X → 0 ≤ Y →
        covariantJetNormSq (I := I) (M := M) g 2
            (slotInsertEndoCc (I := I) (M := M) g 2
              (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤ X ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (permCoeff (I := I) (M := M) g (finRotate 3))
              (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) ≤ Y ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gm) ≤ (C * X * Y) ^ 2 := by
  obtain ⟨C, hC, happ, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 3 (Or.inr rfl)
  refine ⟨C, hC, ?_⟩
  intro gm X Y hX hY hf hi
  rw [connectionDifferenceMetricLoweringCoefficient_eq (I := I) (M := M) g gm]
  exact happ _ _ X Y hX hY hf hi

theorem exists_connectionDifferenceMetricLoweringCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gm) ≤ B R ^ 2 := by
  obtain ⟨ρ, Bi, hρ, hBi, hinner⟩ :=
    exists_rotatedConnectionDifferenceLowOrderOperator_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bf, hBf, hfull⟩ := exists_metricComparisonSlotInsertion_covariantJetNormSq_two_bound (I := I) (M := M) g
  obtain ⟨Ca, hCa, hmul⟩ := exists_connectionDifferenceMetricLoweringCoefficient_product_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => Ca * Bf R * Bi
  refine ⟨ρ, B, hρ, fun R hR =>
    mul_nonneg (mul_nonneg hCa (hBf R hR)) hBi, ?_⟩
  intro gm P hP htie R hR hP2 hPn
  have hi := hinner P gm htie hPn
  have hf : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤ Bf R ^ 2 :=
    hfull gm P hP htie R hR hP2
  exact hmul gm (Bf R) Bi (hBf R hR) hBi hf hi

theorem exists_connectionDifferenceMetricLoweringCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R D2 N : ℝ), 0 ≤ R → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gT -
            connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gU) ≤
        (B R * (D2 + N)) ^ 2 := by
  obtain ⟨ρ, Cc, Bc, hρ, hCc, hBc, hcp, hcb⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨Cr, hCr, hrev⟩ :=
    RicciDeTurckLowOrder.reverse_slot_sobolev_two_bound (I := I) (M := M) g
  obtain ⟨P, hP, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 3 (Or.inr rfl)
  let fr : ℝ := Module.finrank ℝ E
  let a : ℝ := fr * Bc
  let b : ℝ → ℝ := fun R => Cr * (1 + R) * Cc
  let B : ℝ → ℝ := fun R => P * (a + b R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have ha : 0 ≤ a := mul_nonneg hfr hBc
  have hb : ∀ R : ℝ, 0 ≤ R → 0 ≤ b R := fun R hR =>
    mul_nonneg (mul_nonneg hCr (add_nonneg (by norm_num) hR)) hCc
  refine ⟨ρ, B, hρ,
    fun R hR => mul_nonneg hP (add_nonneg ha (hb R hR)), ?_⟩
  intro gT gU T U hT hU hTtie hUtie hTn hUn
    R D2 N hR hD2 hN hT2 hU2 hTU2 hTUn
  let FT : SmoothCcTensor g 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gT g)
  let FU : SmoothCcTensor g 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gU g)
  let WT : SmoothCcTensor g 3 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)
  let WU : SmoothCcTensor g 3 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)
  have hFD : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (fr * D2) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
          fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
        simpa only [FT, FU, fr] using
          RicciDeTurckLowOrder.revSlot_pair_h2 (I := I) (M := M)
            g gT gU T U hT hU hTtie hUtie
      _ ≤ fr ^ 2 * D2 ^ 2 :=
        mul_le_mul_of_nonneg_left hTU2 (sq_nonneg fr)
      _ = (fr * D2) ^ 2 := by ring
  have hFB : covariantJetNormSq (I := I) (M := M) g 2 FU ≤
      (Cr * (1 + R)) ^ 2 := by
    simpa only [FU] using hrev gU U hU hUtie R hR hU2
  have hWT : covariantJetNormSq (I := I) (M := M) g 2 WT ≤ Bc ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
        (permCoeff (I := I) (M := M) g (finRotate 3))
        (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)) ≤ Bc ^ 2
    rw [operatorFieldComposition_permCoeff_left (I := I) (M := M) g,
      covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g]
    exact hcb T gT hTtie hTn
  have hWD : covariantJetNormSq (I := I) (M := M) g 2 (WT - WU) ≤
      (Cc * N) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (permCoeff (I := I) (M := M) g (finRotate 3))
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT) -
        ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (permCoeff (I := I) (M := M) g (finRotate 3))
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) ≤
        (Cc * N) ^ 2
    rw [← operatorFieldComposition_sub_right]
    have hp := operatorFieldComposition_permCoeff_left (I := I) (M := M) g (finRotate 3)
      (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
        RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)
    rw [hp, covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g]
    have hc := hcp T U gT gU hTtie hUtie hTn hUn
    exact hc.trans (pow_le_pow_left₀
      (mul_nonneg hCc (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hTUn hCc) 2)
  have hraw := happ FT FU WT WU
    (fr * D2) (Cr * (1 + R)) Bc (Cc * N)
    (mul_nonneg hfr hD2)
    (mul_nonneg hCr (add_nonneg (by norm_num) hR)) hBc
    (mul_nonneg hCc hN) hFD hFB hWT hWD
  let L : ℝ := P * (a * D2 + b R * N)
  have hL0 : 0 ≤ L :=
    mul_nonneg hP (add_nonneg (mul_nonneg ha hD2)
      (mul_nonneg (hb R hR) hN))
  have hraw' : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gT -
        connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gU) ≤ L ^ 2 := by
    have hraw0 : covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gT -
          connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gU) ≤
        (P * (fr * D2 * Bc + Cr * (1 + R) * (Cc * N))) ^ 2 := by
      simpa only [connectionDifferenceMetricLoweringCoefficient, FT, FU, WT, WU] using hraw
    refine hraw0.trans_eq ?_
    simp only [L, a, b]
    ring
  have hlead : L ≤ B R * (D2 + N) := by
    simp only [L, B]
    calc
      P * (a * D2 + b R * N) ≤
          P * ((a + b R) * (D2 + N)) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg ha hN, mul_nonneg (hb R hR) hD2]) hP
      _ = P * (a + b R) * (D2 + N) := by rw [mul_assoc]
  exact hraw'.trans (pow_le_pow_left₀ hL0 hlead 2)

private theorem quadratic_term_pairing_scale_sq (p l o b d a q : ℝ) :
    (p * ((l * a * q) * o + (b * a) * (d * q))) ^ 2 =
      (p * (l * o + b * d) * a * q) ^ 2 := by
  ring

theorem exists_connectionDifferenceQuadraticCurvatureDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gT -
            connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρop, Bod, hρop, hBod, hop⟩ :=
    exists_connectionDifferenceMetricLoweringCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρob, Bo, hρob, hBo, hob⟩ :=
    exists_connectionDifferenceMetricLoweringCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨L0, L1, hL0, hL1, hlp⟩ :=
    lieSecondOrder_pair_h2 (I := I) (M := M) hDim g
  obtain ⟨Bl, hBl, hlb⟩ :=
    deTurck_lie_term_two_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨C, hC, happ⟩ :=
    exists_quadraticCurvatureProduct_difference_bound hDim g 3 2 (Or.inr rfl)
  let P : ℝ := Real.sqrt C
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  let ρ : ℝ := min ρop ρob
  let Ld : ℝ → ℝ := fun R => L0 R + L1 R
  let B : ℝ → ℝ := fun R =>
    P * (Ld R * Bo R + Bl R * Bod R)
  have hLd : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ld R := fun R hR =>
    add_nonneg (hL0 R hR) (hL1 R hR)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := fun R hR =>
    mul_nonneg hP
      (add_nonneg (mul_nonneg (hLd R hR) (hBo R hR))
        (mul_nonneg (hBl R hR) (hBod R hR)))
  refine ⟨ρ, B, lt_min hρop hρob, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have honeA : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hTnop : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρop :=
    hTn.trans (min_le_left _ _)
  have hUnop : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρop :=
    hUn.trans (min_le_left _ _)
  have hTnob : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρob :=
    hTn.trans (min_le_right _ _)
  let LT : SmoothCcTensor g 3 4 := deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT
  let LU : SmoothCcTensor g 3 4 := deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU
  let OT : SmoothCcTensor g 3 3 := connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gT
  let OU : SmoothCcTensor g 3 3 := connectionDifferenceMetricLoweringCoefficient (I := I) (M := M) g gU
  have hlraw := hlp gT gU T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδ_le hδ0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : ℝ := L0 R * D3 + L1 R * D2 + L1 R * A * D2
  have hX : 0 ≤ X :=
    add_nonneg (add_nonneg (mul_nonneg (hL0 R hR) hD3)
      (mul_nonneg (hL1 R hR) hD2))
      (mul_nonneg (mul_nonneg (hL1 R hR) hA) hD2)
  have hXD : X ≤ Ld R * D := by
    simp only [X, Ld, D]
    exact weighted_three_term_le_product_sum (L0 R) (L1 R) D3 D2 A N
      (hL0 R hR) (hL1 R hR) hD3 hD2 hA hN
  have hXDA : X ≤ Ld R * (1 + A) * D := by
    refine hXD.trans ?_
    exact mul_le_mul_one_add (Ld R) A D (hLd R hR) hA hD
  have hLD : covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤
      (Ld R * (1 + A) * D) ^ 2 := by
    have h0 : covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤ X ^ 2 := by
      simpa only [LT, LU, X] using hlraw
    exact h0.trans (pow_le_pow_left₀ hX hXDA 2)
  have hlU : covariantJetNormSq (I := I) (M := M) g 2 LU ≤
      (Bl R * (1 + A)) ^ 2 := by
    have h0 : covariantJetNormSq (I := I) (M := M) g 2 LU ≤
        (Bl R * A) ^ 2 := by
      simpa only [LU] using hlb gU U hU hUtie hδ_le hδ0 hδU hδZ
        R A hR hA hU2 hU3
    exact h0.trans (pow_le_pow_left₀ (mul_nonneg (hBl R hR) hA)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hBl R hR)) 2)
  have hoT : covariantJetNormSq (I := I) (M := M) g 2 OT ≤ (Bo R) ^ 2 := by
    simpa only [OT] using hob gT T hT hTtie R hR hT2 hTnob
  have hop0 := hop gT gU T U hT hU hTtie hUtie hTnop hUnop
    R D2 N hR hD2 hN hT2 hU2 hTU2 hTUn
  have hsmall : D2 + N ≤ D := by
    simp only [D]
    exact add_le_four_term_sum D3 D2 A N hD3 hD2 hA
  have hoD : covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) ≤
      (Bod R * D) ^ 2 := by
    have h0 : covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) ≤
        (Bod R * (D2 + N)) ^ 2 := by
      simpa only [OT, OU] using hop0
    exact h0.trans (pow_le_pow_left₀
      (mul_nonneg (hBod R hR) (add_nonneg hD2 hN))
      (mul_le_mul_of_nonneg_left hsmall (hBod R hR)) 2)
  have hprod : covariantJetNormSq g 2
      (quadraticCurvatureProduct g LT OT - quadraticCurvatureProduct g LU OU) ≤
      C * ((Bl R * (1 + A)) ^ 2 * (Bod R * D) ^ 2 +
        (Ld R * (1 + A) * D) ^ 2 * (Bo R) ^ 2) := by
    refine (happ LT LU OT OU).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact add_le_add
      (mul_le_mul hlU hoD (covariantJetNormSq_nonneg g _) (sq_nonneg _))
      (mul_le_mul hLD hoT (covariantJetNormSq_nonneg g _) (sq_nonneg _))
  refine hprod.trans ?_
  rw [← mul_pow, ← mul_pow, add_comm]
  have hx := mul_nonneg (mul_nonneg (mul_nonneg (hLd R hR) honeA) hD) (hBo R hR)
  have hy := mul_nonneg (mul_nonneg (hBl R hR) honeA) (mul_nonneg (hBod R hR) hD)
  refine (mul_le_mul_of_nonneg_left
    (DifferentialGeometry.Analysis.sq_add_sq_le_sq_add_of_nonneg hx hy) hC).trans_eq ?_
  rw [← Real.sq_sqrt hC, ← mul_pow]
  exact quadratic_term_pairing_scale_sq P (Ld R) (Bo R) (Bl R) (Bod R) (1 + A) D

theorem exists_deTurckLieCovariantDerivativeSecondOrderCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨Bc, hBc, hconn⟩ := exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 4 4 (Or.inr rfl)
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g perm42301)
  let Cp : ℝ := Real.sqrt J
  let B : ℝ → ℝ := fun R => Ca * Cp * Bc R
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hCp : 0 ≤ Cp := Real.sqrt_nonneg _
  have hCp2 : Cp ^ 2 = J := by
    simpa only [Cp] using Real.sq_sqrt hJ
  have hperm : covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g perm42301) ≤ Cp ^ 2 := by
    change J ≤ Cp ^ 2
    exact hCp2.symm.le
  refine ⟨B, fun R hR =>
    mul_nonneg (mul_nonneg hCa hCp) (hBc R hR), ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3
  have hc := hconn gm P hP htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3
  have hraw := happ
    (permCoeff (I := I) (M := M) g perm42301)
    (connectionDifferenceContravariantInsertionField (I := I) g gm)
    Cp (Bc R * (1 + A)) hCp
    (mul_nonneg (hBc R hR) (add_nonneg (by norm_num) hA))
    hperm hc
  rw [deTurckLieCovariantDerivativeSecondOrderCoefficient_eq_permuted_connection_insertion (I := I) (M := M) g gm]
  refine hraw.trans_eq ?_
  simp only [B]
  ring

theorem exists_connectionDifferenceQuadraticCurvatureDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρ, Bo, hρ, hBo, homega⟩ :=
    exists_connectionDifferenceMetricLoweringCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bl, hBl, harm⟩ := exists_deTurckLieCovariantDerivativeSecondOrderCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨C, hC, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le hDim g 3 3 4
  let B : ℝ → ℝ := fun R => Real.sqrt (36 * C) * Bl R * Bo R
  refine ⟨ρ, B, hρ,
    fun R hR => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hBl R hR)) (hBo R hR), ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3 hPn
  have ho := homega gm P hP htie R hR hP2 hPn
  have hl := harm gm P hP htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3
  rw [connectionDifferenceQuadraticCurvatureDerivativeCoefficient]
  refine (covariantJetNormSq_quadraticCurvatureProduct_le g happ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hl hC) ho
      (covariantJetNormSq_nonneg g _) (mul_nonneg hC (sq_nonneg _)))
    (by norm_num : (0 : ℝ) ≤ 36)).trans_eq ?_
  simp only [B, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 36 * C by positivity)]
  ring

theorem exists_lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρ, Bo, hρ, hBo, hop⟩ :=
    exists_connectionDifferenceQuadraticCurvatureDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ct, hCt, hprod⟩ := exists_tensorThreeTwoProductCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 5 6 (Or.inr rfl)
  let fr : ℝ := Module.finrank ℝ E
  let Cr : ℝ := Real.sqrt Ct
  let B : ℝ → ℝ := fun R => Ca * fr * Bo R * Cr * R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hCr : 0 ≤ Cr := Real.sqrt_nonneg _
  have hCr2 : Cr ^ 2 = Ct := by
    simpa only [Cr] using Real.sq_sqrt hCt
  refine ⟨ρ, B, hρ, fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCa hfr) (hBo R hR)) hCr) hR,
    ?_⟩
  intro gm P W hP htie δ hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  have hop' := hop gm P hP htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hPn
  have honeA : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hslot : covariantJetNormSq (I := I) (M := M) g 2
      (slotExtendIter (I := I) (M := M) g 3 4 2
        (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm)) ≤
      (fr * Bo R * (1 + A)) ^ 2 := by
    refine (covariantJetNormSq_slotExtendIter_le (m := 2) g 3 4 2 _).trans ?_
    calc
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm) ≤
        fr ^ 2 * (Bo R * (1 + A)) ^ 2 :=
          mul_le_mul_of_nonneg_left hop' (pow_nonneg hfr 2)
      _ = (fr * Bo R * (1 + A)) ^ 2 := by ring
  have hp : covariantJetNormSq (I := I) (M := M) g 2
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) ≤ (Cr * R) ^ 2 := by
    refine (hprod W).trans ?_
    calc
      Ct * covariantJetNormSq (I := I) (M := M) g 2 W ≤ Ct * R ^ 2 :=
        mul_le_mul_of_nonneg_left hW2 hCt
      _ = (Cr * R) ^ 2 := by rw [mul_pow, hCr2]
  rw [lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient]
  have hraw := happ
    (slotExtendIter (I := I) (M := M) g 3 4 2
      (connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gm))
    (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
    (fr * Bo R * (1 + A)) (Cr * R)
    (mul_nonneg (mul_nonneg hfr (hBo R hR)) honeA)
    (mul_nonneg hCr hR) hslot hp
  refine hraw.trans_eq ?_
  simp only [B]
  ring

theorem exists_lieCorrectionQuadraticFirstDerivativeCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδP : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρm, Bm, hρm, hBm, hmid⟩ :=
    exists_lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρp, _, Bp, hρp, _, hBp, _, hpair⟩ :=
    pairTrace_h2_bounds hDim g
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 6 2 (Or.inr rfl)
  let ρ : ℝ := min ρm ρp
  let B : ℝ → ℝ := fun R => Ca * Bp * Bm R
  have hρ : 0 < ρ := lt_min hρm hρp
  refine ⟨ρ, B, hρ, fun R hR =>
    mul_nonneg (mul_nonneg hCa hBp) (hBm R hR), ?_⟩
  intro gm P W hP htie δ hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPn
  have hPnM : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρm :=
    hPn.trans (min_le_left _ _)
  have hPnP : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρp :=
    hPn.trans (min_le_right _ _)
  have hm := hmid gm P W hP htie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hW2 hPnM
  have hp : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoublePairTraceCoefficient g gm) ≤ Bp ^ 2 :=
    hpair P gm htie hPnP
  have hs : covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
        (permCoeff (I := I) (M := M) g pairTracePermutation)
        (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm W)) ≤
      (Bm R * (1 + A)) ^ 2 := by
    rw [operatorFieldComposition_permCoeff_left (I := I) (M := M) g pairTracePermutation,
      covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g]
    exact hm
  rw [lieCorrectionQuadraticFirstDerivativeCoefficient]
  have hraw := happ
    (cometricDoublePairTraceCoefficient g gm)
    (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
      (permCoeff (I := I) (M := M) g pairTracePermutation)
      (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gm W))
    Bp (Bm R * (1 + A)) hBp
    (mul_nonneg (hBm R hR) (add_nonneg (by norm_num) hA)) hp hs
  refine hraw.trans_eq ?_
  simp only [B]
  ring

private theorem intermediate_coefficient_pairing_scale_sq (p f c d b r a q : ℝ) :
    (p * ((f * d * a * q) * (c * r) +
      (f * b * a) * (c * q))) ^ 2 =
      (p * f * c * (d * r + b) * a * q) ^ 2 := by
  ring

theorem exists_lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gT T -
            lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρd, Bd, hρd, hBd, hopd⟩ :=
    exists_connectionDifferenceQuadraticCurvatureDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Bb, hρb, hBb, hopb⟩ :=
    exists_connectionDifferenceQuadraticCurvatureDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ct, hCt, hprod⟩ := exists_tensorThreeTwoProductCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨P, hP, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 5 6 (Or.inr rfl)
  let ρ : ℝ := min ρd ρb
  let fr : ℝ := Module.finrank ℝ E
  let Cr : ℝ := Real.sqrt Ct
  let B : ℝ → ℝ := fun R =>
    P * fr * Cr * (Bd R * R + Bb R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hCr : 0 ≤ Cr := Real.sqrt_nonneg _
  have hCr2 : Cr ^ 2 = Ct := by
    simpa only [Cr] using Real.sq_sqrt hCt
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg hP hfr) hCr)
      (add_nonneg (mul_nonneg (hBd R hR) hR) (hBb R hR))
  refine ⟨ρ, B, lt_min hρd hρb, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have honeA : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hTnd : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρd :=
    hTn.trans (min_le_left _ _)
  have hUnd : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρd :=
    hUn.trans (min_le_left _ _)
  have hUnb : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρb :=
    hUn.trans (min_le_right _ _)
  let OT : SmoothCcTensor g 3 4 := connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gT
  let OU : SmoothCcTensor g 3 4 := connectionDifferenceQuadraticCurvatureDerivativeCoefficient (I := I) (M := M) g gU
  let ST : SmoothCcTensor g 5 6 :=
    slotExtendIter (I := I) (M := M) g 3 4 2 OT
  let SU : SmoothCcTensor g 5 6 :=
    slotExtendIter (I := I) (M := M) g 3 4 2 OU
  let PT : SmoothCcTensor g 3 5 := tensorThreeTwoProductCoefficient (I := I) (M := M) g T
  let PU : SmoothCcTensor g 3 5 := tensorThreeTwoProductCoefficient (I := I) (M := M) g U
  have hoD : covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) ≤
      (Bd R * (1 + A) * D) ^ 2 := by
    simpa only [OT, OU, D] using
      hopd gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
        hTnd hUnd R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hoB : covariantJetNormSq (I := I) (M := M) g 2 OU ≤
      (Bb R * (1 + A)) ^ 2 := by
    simpa only [OU] using
      hopb gU U hU hUtie hδ_le hδ0 hδU hδZ
        R A hR hA hU2 hU3 hUnb
  have hsD : covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) ≤
      (fr * Bd R * (1 + A) * D) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (slotExtendIter (I := I) (M := M) g 3 4 2 OT -
        slotExtendIter (I := I) (M := M) g 3 4 2 OU) ≤ _
    rw [← DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtendIter (I := I) (M := M) g 3 4 2 (OT - OU)) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) := by
          simpa only [fr] using covariantJetNormSq_slotExtendIter_le (m := 2) g 3 4 2 (OT - OU)
      _ ≤ fr ^ 2 * (Bd R * (1 + A) * D) ^ 2 :=
        mul_le_mul_of_nonneg_left hoD (sq_nonneg fr)
      _ = (fr * Bd R * (1 + A) * D) ^ 2 := by ring
  have hsB : covariantJetNormSq (I := I) (M := M) g 2 SU ≤
      (fr * Bb R * (1 + A)) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (slotExtendIter (I := I) (M := M) g 3 4 2 OU) ≤ _
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtendIter (I := I) (M := M) g 3 4 2 OU) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 OU := by
          simpa only [fr] using covariantJetNormSq_slotExtendIter_le (m := 2) g 3 4 2 OU
      _ ≤ fr ^ 2 * (Bb R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hoB (sq_nonneg fr)
      _ = (fr * Bb R * (1 + A)) ^ 2 := by ring
  have hpT : covariantJetNormSq (I := I) (M := M) g 2 PT ≤ (Cr * R) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (tensorThreeTwoProductCoefficient (I := I) (M := M) g T) ≤ _
    refine (hprod T).trans ?_
    calc
      Ct * covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ct * R ^ 2 :=
        mul_le_mul_of_nonneg_left hT2 hCt
      _ = (Cr * R) ^ 2 := by rw [mul_pow, hCr2]
  have hsmall : D2 ≤ D := by
    simp only [D]
    nlinarith [mul_nonneg hA hD2]
  have hpD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
      (Cr * D) ^ 2 := by
    have h0 : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
        (Cr * D2) ^ 2 := by
      change covariantJetNormSq (I := I) (M := M) g 2
        (tensorThreeTwoProductCoefficient (I := I) (M := M) g T -
          tensorThreeTwoProductCoefficient (I := I) (M := M) g U) ≤ _
      rw [← tensorThreeTwoProductCoefficient_sub]
      refine (hprod (T - U)).trans ?_
      calc
        Ct * covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ Ct * D2 ^ 2 :=
          mul_le_mul_of_nonneg_left hTU2 hCt
        _ = (Cr * D2) ^ 2 := by rw [mul_pow, hCr2]
    exact h0.trans (pow_le_pow_left₀ (mul_nonneg hCr hD2)
      (mul_le_mul_of_nonneg_left hsmall hCr) 2)
  have hraw := happ ST SU PT PU
    (fr * Bd R * (1 + A) * D) (fr * Bb R * (1 + A))
    (Cr * R) (Cr * D)
    (mul_nonneg (mul_nonneg (mul_nonneg hfr (hBd R hR)) honeA) hD)
    (mul_nonneg (mul_nonneg hfr (hBb R hR)) honeA)
    (mul_nonneg hCr hR) (mul_nonneg hCr hD)
    hsD hsB hpT hpD
  have h0 : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gT T -
        lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gU U) ≤
      (P * ((fr * Bd R * (1 + A) * D) * (Cr * R) +
        (fr * Bb R * (1 + A)) * (Cr * D))) ^ 2 := by
    simpa only [lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient, ST, SU, PT, PU, OT, OU] using hraw
  refine h0.trans_eq ?_
  simpa only [B] using
    intermediate_coefficient_pairing_scale_sq P fr Cr (Bd R) (Bb R) R (1 + A) D

private theorem first_derivative_coefficient_pairing_scale_sq (p c m b d a q : ℝ) :
    (p * ((c * q) * (m * a) + b * (d * a * q))) ^ 2 =
      (p * (c * m + b * d) * a * q) ^ 2 := by
  ring

theorem exists_lieCorrectionQuadraticFirstDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gT T -
            lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρmd, Bmd, hρmd, hBmd, hmidd⟩ :=
    exists_lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρmb, Bmb, hρmb, hBmb, hmidb⟩ :=
    exists_lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρpp, Cp, Bp, hρpp, hCp, hBp, hpairp, hbddp⟩ :=
    pairTrace_h2_bounds hDim g
  obtain ⟨P, hP, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 6 2 (Or.inr rfl)
  let ρ : ℝ := min (min ρmd ρmb) ρpp
  let B : ℝ → ℝ := fun R =>
    P * (Cp * Bmb R + Bp * Bmd R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := fun R hR =>
    mul_nonneg hP
      (add_nonneg (mul_nonneg hCp (hBmb R hR))
        (mul_nonneg hBp (hBmd R hR)))
  have hρ : 0 < ρ := lt_min (lt_min hρmd hρmb) hρpp
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have honeA : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hND : N ≤ D := by
    simp only [D]
    nlinarith [mul_nonneg hA hD2]
  have hTnmd : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρmd :=
    hTn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUnmd : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρmd :=
    hUn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTnmb : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρmb :=
    hTn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hTnpp : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρpp :=
    hTn.trans (min_le_right _ _)
  have hUnpp : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρpp :=
    hUn.trans (min_le_right _ _)
  have hUnpb : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρpp :=
    hUn.trans (min_le_right _ _)
  let MT : SmoothCcTensor g 3 6 := lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gT T
  let MU : SmoothCcTensor g 3 6 := lieCorrectionQuadraticFirstDerivativeIntermediateCoefficient (I := I) (M := M) g gU U
  let ST : SmoothCcTensor g 3 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 6 6
      (permCoeff (I := I) (M := M) g pairTracePermutation) MT
  let SU : SmoothCcTensor g 3 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 6 6
      (permCoeff (I := I) (M := M) g pairTracePermutation) MU
  let PT : SmoothCcTensor g 6 2 := cometricDoublePairTraceCoefficient g gT
  let PU : SmoothCcTensor g 6 2 := cometricDoublePairTraceCoefficient g gU
  have hmD : covariantJetNormSq (I := I) (M := M) g 2 (MT - MU) ≤
      (Bmd R * (1 + A) * D) ^ 2 := by
    simpa only [MT, MU, D] using
      hmidd gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
        hTnmd hUnmd R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hmT : covariantJetNormSq (I := I) (M := M) g 2 MT ≤
      (Bmb R * (1 + A)) ^ 2 := by
    simpa only [MT] using
      hmidb gT T T hT hTtie hδ_le hδ0 hδT hδZ
        R A hR hA hT2 hT3 hT2 hTnmb
  have hsD : covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) ≤
      (Bmd R * (1 + A) * D) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation) MT -
        ccOperatorFieldComp (I := I) (M := M) g 3 6 6
          (permCoeff (I := I) (M := M) g pairTracePermutation) MU) ≤ _
    rw [← operatorFieldComposition_sub_right]
    have hp := operatorFieldComposition_permCoeff_left (I := I) (M := M) g pairTracePermutation (MT - MU)
    rw [hp, covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g]
    exact hmD
  have hsT : covariantJetNormSq (I := I) (M := M) g 2 ST ≤
      (Bmb R * (1 + A)) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 3 6 6
        (permCoeff (I := I) (M := M) g pairTracePermutation) MT) ≤ _
    rw [operatorFieldComposition_permCoeff_left (I := I) (M := M) g,
      covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g]
    exact hmT
  have hp0 := hpairp T U gT gU hTtie hUtie hTnpp hUnpp
  have hpD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
      (Cp * D) ^ 2 := by
    have h0 : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
        (Cp * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
      simpa only [PT, PU] using hp0
    have hnormD : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ D :=
      hTUn.trans hND
    exact h0.trans (pow_le_pow_left₀
      (mul_nonneg hCp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hnormD hCp) 2)
  have hpU : covariantJetNormSq (I := I) (M := M) g 2 PU ≤ Bp ^ 2 := by
    simpa only [PU] using hbddp U gU hUtie hUnpb
  have hraw := happ PT PU ST SU
    (Cp * D) Bp (Bmb R * (1 + A)) (Bmd R * (1 + A) * D)
    (mul_nonneg hCp hD) hBp (mul_nonneg (hBmb R hR) honeA)
    (mul_nonneg (mul_nonneg (hBmd R hR) honeA) hD)
    hpD hpU hsT hsD
  have h0 : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gT T -
        lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gU U) ≤
      (P * ((Cp * D) * (Bmb R * (1 + A)) +
        Bp * (Bmd R * (1 + A) * D))) ^ 2 := by
    simpa only [lieCorrectionQuadraticFirstDerivativeCoefficient, PT, PU, ST, SU, MT, MU] using hraw
  refine h0.trans_eq ?_
  simpa only [B] using
    first_derivative_coefficient_pairing_scale_sq P Cp (Bmb R) Bp (Bmd R) (1 + A) D

theorem exists_lowOrderFirstDerivativeCoefficientPath_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρr, Br, hρr, hBr, hric⟩ :=
    exists_ricciConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρv, Bv, hρv, hBv, hvb⟩ :=
    exists_lieCorrectionZeroVectorBundleDerivativeCoefficient_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρa, Ba, hρa, hBa, hamix⟩ :=
    exists_lieCorrectionZeroMixedConnectionDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρr (min ρv ρa)
  let L : ℝ → ℝ := fun R =>
    2 * (2 * (4 * Br R ^ 2 + Bv R ^ 2) + Ba R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hρ : 0 < ρ := lt_min hρr (lt_min hρv hρa)
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (by norm_num)
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg (Br R)))
            (sq_nonneg (Bv R))))
        (sq_nonneg (Ba R)))
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hTn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgm
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  have hPnr : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρr :=
    hPn.trans (min_le_left _ _)
  have hPnv : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρv :=
    hPn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hPna : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρa :=
    hPn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr := hric gm P T hPsymm hT hPtie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hT2 hPnr
  have hv := hvb gm P T hPsymm hPtie hδ_le hδ0 hδP
    R A hR hA hP2 hP3 hT2 hPnv
  have ha := hamix gm P T hPsymm hPtie hδ_le hδ0 hδP
    R A hR hA hP2 hP3 hT2 hPna
  have hrs : covariantJetNormSq (I := I) (M := M) g 2
      ((-2 * s : ℝ) • ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm T) ≤
      4 * (Br R * (1 + A)) ^ 2 := by
    have hscalar : |(-2 * s : ℝ)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      norm_num
      linarith [hs.2]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      covariantJetNormSq_smul_le_of_abs_le hscalar hr
  have hvs := MetricPathCoefficient.radial_jet_le hs hv
  have has := MetricPathCoefficient.radial_jet_le hs ha
  rw [lowOrderFirstDerivativeCoefficientPath]
  rw [← hgm]
  set X := (-2 * s : ℝ) •
    ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm T with hX
  set Y := s •
    lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm T with hY
  set Z := s •
    lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm g T with hZ
  have hvs' : covariantJetNormSq (I := I) (M := M) g 2 Y ≤
      (Bv R * (1 + A)) ^ 2 := by simpa only [Y] using hvs
  have has' : covariantJetNormSq (I := I) (M := M) g 2 Z ≤
      (Ba R * (1 + A)) ^ 2 := by simpa only [Z] using has
  have hrv := covariantJetNormSq_add_le (I := I) (M := M) g 2
    X Y
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 2
          (X + Y) + covariantJetNormSq (I := I) (M := M) g 2 Z) ≤
      2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2
            X + covariantJetNormSq (I := I) (M := M) g 2 Y) +
        covariantJetNormSq (I := I) (M := M) g 2 Z) :=
        mul_le_mul_of_nonneg_left (add_le_add hrv le_rfl) (by norm_num)
    _ ≤ 2 * (2 * (4 * (Br R * (1 + A)) ^ 2 +
          (Bv R * (1 + A)) ^ 2) +
        (Ba R * (1 + A)) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hrs hvs') (by norm_num))
          has') (by norm_num)
    _ = L R * (1 + A) ^ 2 := by simp only [L]; ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm

theorem exists_affineLowOrderFirstDerivativeCoefficientPath_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρl, Bl, hρl, hBl, hlow⟩ :=
    exists_lowOrderFirstDerivativeCoefficientPath_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρq, Bq, hρq, hBq, hquad⟩ :=
    exists_lieCorrectionQuadraticFirstDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρl ρq
  let L : ℝ → ℝ := fun R => 2 * (Bl R ^ 2 + Bq R ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hρ : 0 < ρ := lt_min hρl hρq
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (Bl R)) (sq_nonneg (Bq R)))
  refine ⟨ρ, B, hρ, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hTn s hs
  have hl := hlow T hT hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
    (hTn.trans (min_le_left _ _)) hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgm
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 (hTn.trans (min_le_right _ _)) hs
  have hq := hquad gm P T hPsymm hPtie hδ_le hδ0 hδP hδZ
    R A hR hA hP2 hP3 hT2 hPn
  have hqs := MetricPathCoefficient.radial_jet_le hs hq
  rw [affineLowOrderFirstDerivativeCoefficientPath]
  rw [← hgm]
  set X := lowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s with hX
  set Y := s •
    lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gm T with hY
  have hqs' : covariantJetNormSq (I := I) (M := M) g 2 Y ≤
      (Bq R * (1 + A)) ^ 2 := by simpa only [Y] using hqs
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
        covariantJetNormSq (I := I) (M := M) g 2 Y) ≤
      2 * ((Bl R * (1 + A)) ^ 2 + (Bq R * (1 + A)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hl hqs') (by norm_num)
    _ = L R * (1 + A) ^ 2 := by simp only [L]; ring
    _ = (B R * (1 + A)) ^ 2 := by
      have hBR : B R ^ 2 = L R := by
        simpa only [B] using Real.sq_sqrt (hL R hR)
      simpa only [mul_pow] using
        congrArg (fun x : ℝ => x * (1 + A) ^ 2) hBR.symm

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_nonneg
    exists_covariantJetNormSq_two_operatorFieldComposition_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs
    permCoeff ccTensor02Symm_eq_self)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc slotInsertEndoCc_sub)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

noncomputable def lowOrderFirstDerivativePathIntegral
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 3 2
    (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδ hδZ)

noncomputable def lowOrderFirstDerivativePathIntegralDifference
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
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
      affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s -
        affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g U hδU hδZ s)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδT hδZ)
      (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g U hδU hδZ))

omit [SigmaCompactSpace M] in
theorem lowOrderFirstDerivativePathIntegral_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    lowOrderFirstDerivativePathIntegral (I := I) (M := M) g T hδ_lt hδT hδZ -
        lowOrderFirstDerivativePathIntegral (I := I) (M := M) g U hδ_lt hδU hδZ =
      lowOrderFirstDerivativePathIntegralDifference (I := I) (M := M)
        g T U hδ_lt hδT hδU hδZ := by
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  exact pathIntegralCoeffField_sub g
    (Φ := affineLowOrderFirstDerivativeCoefficientPath g T hδT hδZ)
    (Ψ := affineLowOrderFirstDerivativeCoefficientPath g U hδU hδZ)
    metricPerturbationPathDomain_isOpen hSI
    (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth g T hδT hδZ)
    (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth g U hδU hδZ)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_connectionDifferenceInsertionInnerDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (D2 : ℝ), 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g T -
            connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g U) ≤
        (C * D2) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  let P : SmoothCcTensor g 3 3 :=
    permCoeff (I := I) (M := M) g (finRotate 3)
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let fr : ℝ := Module.finrank ℝ E
  let L : ℝ := K * fr ^ 2 * J
  let C : ℝ := Real.sqrt L
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = L := by
    simpa only [C] using Real.sq_sqrt hL
  refine ⟨C, hC, ?_⟩
  intro T U hT hU D2 hD2 hTU2
  let D : SmoothCcTensor g 0 2 := T - U
  have hraise := (DifferentialGeometry.Analysis.Sobolev.symmRaiseEndo_sub g T U).symm
  have hins : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 2
        (symmRaiseEndo (I := I) (M := M) g D)) ≤
        fr ^ 2 * D2 ^ 2 := by
    refine (covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 2 2 D).trans ?_
    exact mul_le_mul_of_nonneg_left
      (by simpa only [D] using hTU2) (pow_nonneg hfr 2)
  have hform :
      connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g T -
          connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g U =
        ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (slotInsertEndoCc (I := I) (M := M) g 2
            (symmRaiseEndo (I := I) (M := M) g D)) P := by
    rw [connectionDifferenceInsertionInnerDerivativeCoefficient, connectionDifferenceInsertionInnerDerivativeCoefficient, ← operatorFieldComposition_sub_left,
      ← slotInsertEndoCc_sub, hraise]
  rw [hform]
  refine (happ _ _).trans ?_
  calc
    K * covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 2
            (symmRaiseEndo (I := I) (M := M) g D)) * J ≤
        K * (fr ^ 2 * D2 ^ 2) * J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hins hK) hJ
    _ = L * D2 ^ 2 := by simp only [L]; ring
    _ = (C * D2) ^ 2 := by rw [mul_pow, hCsq]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_connectionDifferenceInsertionInnerDerivativeCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : SmoothCcTensor g 0 2)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W) ≤
        (C * R) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  let P : SmoothCcTensor g 3 3 :=
    permCoeff (I := I) (M := M) g (finRotate 3)
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let fr : ℝ := Module.finrank ℝ E
  let L : ℝ := K * fr ^ 2 * J
  let C : ℝ := Real.sqrt L
  have hJ : 0 ≤ J := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = L := by
    simpa only [C] using Real.sq_sqrt hL
  refine ⟨C, hC, ?_⟩
  intro W hW R hR hW2
  have hins : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 2
        (symmRaiseEndo (I := I) (M := M) g W)) ≤
        fr ^ 2 * R ^ 2 := by
    refine (covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 2 2 W).trans ?_
    exact mul_le_mul_of_nonneg_left hW2 (pow_nonneg hfr 2)
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient]
  refine (happ _ _).trans ?_
  calc
    K * covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 2
            (symmRaiseEndo (I := I) (M := M) g W)) * J ≤
        K * (fr ^ 2 * R ^ 2) * J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hins hK) hJ
    _ = L * R ^ 2 := by simp only [L]; ring
    _ = (C * R) ^ 2 := by rw [mul_pow, hCsq]

theorem exists_connectionDifferenceInsertionInnerActionCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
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
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R D2 N : ℝ), 0 ≤ R → 0 ≤ D2 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gT T -
            connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gU U) ≤
        (B * (D2 + R * N)) ^ 2 := by
  obtain ⟨ρ, Cp, Cb, hρ, hCp, hCb, hpair, hbdd⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨Ci, hCi, hinPair⟩ :=
    exists_connectionDifferenceInsertionInnerDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Cib, hCib, hinBdd⟩ :=
    exists_connectionDifferenceInsertionInnerDerivativeCoefficient_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 3 (Or.inr rfl)
  let B : ℝ := Ca * max (Ci * Cb) (Cib * Cp)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie hTn hUn
    R D2 N hR hD2 hN hU2 hTU2 hTUn
  let IT : SmoothCcTensor g 3 3 := connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g T
  let IU : SmoothCcTensor g 3 3 := connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g U
  let CT : SmoothCcTensor g 3 3 :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT
  let CU : SmoothCcTensor g 3 3 :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU
  have hTnp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ := hTn
  have hUnp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ := hUn
  have hTnb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ := hTn
  have hITdiff : covariantJetNormSq (I := I) (M := M) g 2 (IT - IU) ≤
      (Ci * D2) ^ 2 := by
    simpa only [IT, IU] using hinPair T U hT hU D2 hD2 hTU2
  have hIU : covariantJetNormSq (I := I) (M := M) g 2 IU ≤
      (Cib * R) ^ 2 := by
    simpa only [IU] using hinBdd U hU R hR hU2
  have hCT : covariantJetNormSq (I := I) (M := M) g 2 CT ≤ Cb ^ 2 := by
    simpa only [CT] using hbdd T gT hTtie hTnb
  have hCdiff : covariantJetNormSq (I := I) (M := M) g 2 (CT - CU) ≤
      (Cp * N) ^ 2 := by
    have hp := hpair T U gT gU hTtie hUtie hTnp hUnp
    exact hp.trans
      (pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hTUn hCp) 2)
  have h := happ IT IU CT CU (Ci * D2) (Cib * R) Cb (Cp * N)
    (mul_nonneg hCi hD2) (mul_nonneg hCib hR) hCb (mul_nonneg hCp hN) hITdiff hIU hCT hCdiff
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  dsimp only [B]
  have hl := mul_le_mul_of_nonneg_right (le_max_left (Ci * Cb) (Cib * Cp)) (mul_nonneg hCa hD2)
  have hr := mul_le_mul_of_nonneg_right (le_max_right (Ci * Cb) (Cib * Cp))
    (mul_nonneg hCa (mul_nonneg hR hN))
  linarith only [hl, hr]

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_nonneg
    covariantJetNormSq_reindexCoefficientInputSlots covariantJetNormSq_smul)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev (metricConnectionDifferenceLoweredCoefficient)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp operatorFieldComposition_sub_left ccTensorToHs pureTrace slotExtendIter)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

private lemma le_square_one_add (x : ℝ) :
    x ≤ (1 + x) ^ 2 := by
  nlinarith only [sq_nonneg x]

private lemma second_le_four_term_sum
    (D3 D2 A N : ℝ) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hA : 0 ≤ A) (hN : 0 ≤ N) :
    D2 ≤ D3 + D2 + A * D2 + N := by
  nlinarith only [hD3, hN, mul_nonneg hA hD2]

private lemma first_le_four_term_sum
    (D3 D2 A N : ℝ) (hD2 : 0 ≤ D2) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    D3 ≤ D3 + D2 + A * D2 + N := by
  nlinarith only [hD2, hN, mul_nonneg hA hD2]

private lemma middle_le_four_term_sum
    (D3 D2 A N : ℝ) (hD3 : 0 ≤ D3) (hN : 0 ≤ N) :
    D2 + A * D2 ≤ D3 + D2 + A * D2 + N := by
  linarith only [hD3, hN]

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

private lemma mul_sq_mul_sq (a b : ℝ) : a ^ 2 * b ^ 2 = (a * b) ^ 2 := by
  rw [mul_pow]

private lemma reassociate_four_factor_sq_left (a b c d : ℝ) :
    (a * (b * d) * c) ^ 2 = (a * b * c * d) ^ 2 := by
  ring

private lemma reassociate_four_factor_sq_left' (a b c d : ℝ) :
    (a * b * (c * d)) ^ 2 = (a * b * c * d) ^ 2 := by
  ring

private lemma factor_common_product (p a b c d : ℝ) :
    p * (a * c * d + b * c * d) = p * (a + b) * c * d := by
  ring

private lemma mixed_pairing_scale_sq (p a b c d e f : ℝ) :
    (p * ((a * d) * (b * c) + e * (f * c * d))) ^ 2 =
      (p * (a * b + e * f) * c * d) ^ 2 := by
  ring

theorem exists_lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (σ : Equiv.Perm (Fin 4))
        (gT gU : SmoothRiemannianMetric I M)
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
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gT g T σ -
            lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gU g U σ) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρ, hρ, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2p, ht2b⟩ := traceBounds 2
  obtain ⟨Ct3, Bt3, hCt3, hBt3, ht3p, ht3b⟩ := traceBounds 3
  obtain ⟨Ct4, Bt4, hCt4, hBt4, ht4p, ht4b⟩ := traceBounds 4
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, hprod⟩ := exists_tensorThreeTwoProductCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨C0, hC0, happ0, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 5 (Or.inr rfl)
  obtain ⟨C1, hC1, happ1, hpair1⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 5 3 (Or.inr rfl)
  obtain ⟨C2, hC2, happ2, hpair2⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 6 (Or.inr rfl)
  obtain ⟨C3, hC3, happ3, hpair3⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 6 4 (Or.inr rfl)
  obtain ⟨C4, hC4, happ4, hpair4⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 4 2 (Or.inr rfl)
  let fr : ℝ := Module.finrank ℝ E
  let Jm : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
  let FP : ℝ := 1 + Cp
  let FM : ℝ := 1 + fr ^ 3
  let M1 : ℝ := 1 + Jm
  let S0 : ℝ → ℝ := fun R => C0 * (FP * R) * M1
  let D0 : ℝ := C0 * FP * M1
  let S1 : ℝ → ℝ := fun R => C1 * Bt3 * S0 R
  let D1 : ℝ → ℝ := fun R => C1 * (Ct3 * S0 R + Bt3 * D0)
  let SM : ℝ → ℝ := fun R => FM * Bm R
  let DM : ℝ → ℝ := fun R => FM * (B0m R + B1m R)
  let S2 : ℝ → ℝ := fun R => C2 * SM R * S1 R
  let D2c : ℝ → ℝ := fun R => C2 * (DM R * S1 R + SM R * D1 R)
  let S3 : ℝ → ℝ := fun R => C3 * Bt4 * S2 R
  let D3c : ℝ → ℝ := fun R => C3 * (Ct4 * S2 R + Bt4 * D2c R)
  let D4c : ℝ → ℝ := fun R => C4 * (Ct2 * S3 R + Bt2 * D3c R)
  let B : ℝ → ℝ := D4c
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hJm : 0 ≤ Jm := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hFP : 0 ≤ FP := add_nonneg (by norm_num) hCp
  have hFM : 0 ≤ FM := add_nonneg (by norm_num) (pow_nonneg hfr 3)
  have hM1 : 0 ≤ M1 := add_nonneg (by norm_num) hJm
  have hS0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S0 R := fun R hR =>
    mul_nonneg (mul_nonneg hC0 (mul_nonneg hFP hR)) hM1
  have hD0 : 0 ≤ D0 := mul_nonneg (mul_nonneg hC0 hFP) hM1
  have hS1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S1 R := fun R hR =>
    mul_nonneg (mul_nonneg hC1 hBt3) (hS0 R hR)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := fun R hR =>
    mul_nonneg hC1
      (add_nonneg (mul_nonneg hCt3 (hS0 R hR)) (mul_nonneg hBt3 hD0))
  have hSM : ∀ R : ℝ, 0 ≤ R → 0 ≤ SM R := fun R hR =>
    mul_nonneg hFM (hBm R hR)
  have hDM : ∀ R : ℝ, 0 ≤ R → 0 ≤ DM R := fun R hR =>
    mul_nonneg hFM (add_nonneg (hB0m R hR) (hB1m R hR))
  have hS2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2 R := fun R hR =>
    mul_nonneg (mul_nonneg hC2 (hSM R hR)) (hS1 R hR)
  have hD2c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D2c R := fun R hR =>
    mul_nonneg hC2
      (add_nonneg (mul_nonneg (hDM R hR) (hS1 R hR))
        (mul_nonneg (hSM R hR) (hD1 R hR)))
  have hS3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S3 R := fun R hR =>
    mul_nonneg (mul_nonneg hC3 hBt4) (hS2 R hR)
  have hD3c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D3c R := fun R hR =>
    mul_nonneg hC3
      (add_nonneg (mul_nonneg hCt4 (hS2 R hR))
        (mul_nonneg hBt4 (hD2c R hR)))
  have hD4c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D4c R := fun R hR =>
    mul_nonneg hC4
      (add_nonneg (mul_nonneg hCt2 (hS3 R hR))
        (mul_nonneg hBt2 (hD3c R hR)))
  refine ⟨ρ, B, hρ, fun R hR => hD4c R hR, ?_⟩
  intro σ gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have h1A : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hNle : N ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_left
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
  have hD2le : D2 ≤ D := by
    dsimp only [D]
    exact second_le_four_term_sum D3 D2 A N hD3 hD2 hA hN
  let PrT : SmoothCcTensor g 3 5 := tensorThreeTwoProductCoefficient (I := I) (M := M) g T
  let PrU : SmoothCcTensor g 3 5 := tensorThreeTwoProductCoefficient (I := I) (M := M) g U
  let Mo : SmoothCcTensor g 3 3 := RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g
  let T2T : SmoothCcTensor g 4 2 := reindexedPureTrace g gT 2 σ
  let T2U : SmoothCcTensor g 4 2 := reindexedPureTrace g gU 2 σ
  let T3T : SmoothCcTensor g 5 3 := reindexedPureTrace g gT 3
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T3U : SmoothCcTensor g 5 3 := reindexedPureTrace g gU 3
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T4T : SmoothCcTensor g 6 4 := reindexedPureTrace g gT 4
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let T4U : SmoothCcTensor g 6 4 := reindexedPureTrace g gU 4
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let McT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g
  let McU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g
  let ExT : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 McT
  let ExU : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 McU
  let Z0T : SmoothCcTensor g 3 5 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 5 PrT Mo
  let Z0U : SmoothCcTensor g 3 5 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 5 PrU Mo
  let Z1T : SmoothCcTensor g 3 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 5 3 T3T Z0T
  let Z1U : SmoothCcTensor g 3 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 5 3 T3U Z0U
  let Z2T : SmoothCcTensor g 3 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 6 ExT Z1T
  let Z2U : SmoothCcTensor g 3 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 6 ExU Z1U
  let Z3T : SmoothCcTensor g 3 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 6 4 T4T Z2T
  let Z3U : SmoothCcTensor g 3 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 6 4 T4U Z2U
  let Z4T : SmoothCcTensor g 3 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 4 2 T2T Z3T
  let Z4U : SmoothCcTensor g 3 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 4 2 T2U Z3U
  have hCp_le : Cp ≤ FP ^ 2 := by
    dsimp only [FP]
    exact le_square_one_add Cp
  have hJm_le : Jm ≤ M1 ^ 2 := by
    dsimp only [M1]
    exact le_square_one_add Jm
  have hPrT : covariantJetNormSq (I := I) (M := M) g 2 PrT ≤ (FP * R) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 PrT ≤
          Cp * covariantJetNormSq (I := I) (M := M) g 2 T := by
        simpa only [PrT] using hprod T
      _ ≤ Cp * R ^ 2 := mul_le_mul_of_nonneg_left hT2 hCp
      _ ≤ FP ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right hCp_le (sq_nonneg R)
      _ = (FP * R) ^ 2 := mul_sq_mul_sq FP R
  have hPrU : covariantJetNormSq (I := I) (M := M) g 2 PrU ≤ (FP * R) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 PrU ≤
          Cp * covariantJetNormSq (I := I) (M := M) g 2 U := by
        simpa only [PrU] using hprod U
      _ ≤ Cp * R ^ 2 := mul_le_mul_of_nonneg_left hU2 hCp
      _ ≤ FP ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right hCp_le (sq_nonneg R)
      _ = (FP * R) ^ 2 := mul_sq_mul_sq FP R
  have hPrD : covariantJetNormSq (I := I) (M := M) g 2 (PrT - PrU) ≤
      (FP * D) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (PrT - PrU) =
          covariantJetNormSq (I := I) (M := M) g 2
            (tensorThreeTwoProductCoefficient (I := I) (M := M) g (T - U)) := by
        dsimp only [PrT, PrU]
        rw [tensorThreeTwoProductCoefficient_sub]
      _ ≤ Cp * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := hprod (T - U)
      _ ≤ Cp * D2 ^ 2 := mul_le_mul_of_nonneg_left hTU2 hCp
      _ ≤ FP ^ 2 * D ^ 2 :=
        (mul_le_mul_of_nonneg_right hCp_le (sq_nonneg D2)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hD2 hD2le 2) (sq_nonneg FP))
      _ = (FP * D) ^ 2 := mul_sq_mul_sq FP D
  have hMo : covariantJetNormSq (I := I) (M := M) g 2 Mo ≤ M1 ^ 2 := by
    simpa only [Mo, Jm] using hJm_le
  have hT2U : covariantJetNormSq (I := I) (M := M) g 2 T2U ≤ Bt2 ^ 2 := by
    dsimp only [T2U]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht2b U gU hUtie hUn
  have hT2D : covariantJetNormSq (I := I) (M := M) g 2 (T2T - T2U) ≤
      (Ct2 * D) ^ 2 := by
    have hraw := ht2p T U gT gU hTtie hUtie
      hTn hUn
    have hmul : Ct2 * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Ct2 * D :=
      (mul_le_mul_of_nonneg_left hTUn hCt2).trans
        (mul_le_mul_of_nonneg_left hNle hCt2)
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T2T - T2U) =
          covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace g gT 2 -
              pureTrace g gU 2) := by
        dsimp only [T2T, T2U]
        rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
      _ ≤ (Ct2 * ‖ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) (T - U)‖) ^ 2 := hraw
      _ ≤ (Ct2 * D) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCt2 (norm_nonneg _)) hmul 2
  have hT3T : covariantJetNormSq (I := I) (M := M) g 2 T3T ≤ Bt3 ^ 2 := by
    dsimp only [T3T]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht3b T gT hTtie hTn
  have hT3U : covariantJetNormSq (I := I) (M := M) g 2 T3U ≤ Bt3 ^ 2 := by
    dsimp only [T3U]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht3b U gU hUtie hUn
  have hT3D : covariantJetNormSq (I := I) (M := M) g 2 (T3T - T3U) ≤
      (Ct3 * D) ^ 2 := by
    have hraw := ht3p T U gT gU hTtie hUtie
      hTn hUn
    have hmul : Ct3 * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Ct3 * D :=
      (mul_le_mul_of_nonneg_left hTUn hCt3).trans
        (mul_le_mul_of_nonneg_left hNle hCt3)
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T3T - T3U) =
          covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace g gT 3 -
              pureTrace g gU 3) := by
        dsimp only [T3T, T3U]
        rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
      _ ≤ (Ct3 * ‖ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) (T - U)‖) ^ 2 := hraw
      _ ≤ (Ct3 * D) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCt3 (norm_nonneg _)) hmul 2
  have hT4U : covariantJetNormSq (I := I) (M := M) g 2 T4U ≤ Bt4 ^ 2 := by
    dsimp only [T4U]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht4b U gU hUtie hUn
  have hT4D : covariantJetNormSq (I := I) (M := M) g 2 (T4T - T4U) ≤
      (Ct4 * D) ^ 2 := by
    have hraw := ht4p T U gT gU hTtie hUtie
      hTn hUn
    have hmul : Ct4 * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Ct4 * D :=
      (mul_le_mul_of_nonneg_left hTUn hCt4).trans
        (mul_le_mul_of_nonneg_left hNle hCt4)
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (T4T - T4U) =
          covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace g gT 4 -
              pureTrace g gU 4) := by
        dsimp only [T4T, T4U]
        rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
      _ ≤ (Ct4 * ‖ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) (T - U)‖) ^ 2 := hraw
      _ ≤ (Ct4 * D) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCt4 (norm_nonneg _)) hmul 2
  have hMcT : covariantJetNormSq (I := I) (M := M) g 2 McT ≤
      (Bm R * (1 + A)) ^ 2 := by
    simpa only [McT] using
      hmcdb gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3
  have hMcU : covariantJetNormSq (I := I) (M := M) g 2 McU ≤
      (Bm R * (1 + A)) ^ 2 := by
    simpa only [McU] using
      hmcdb gU U hU hUtie hδ_le hδ0 hδU R A hR hA hU2 hU3
  let M0 : ℝ := B0m R * D3 + B1m R * D2 + B1m R * A * D2
  have hM0 : 0 ≤ M0 := by
    dsimp only [M0]
    exact add_nonneg
      (add_nonneg (mul_nonneg (hB0m R hR) hD3)
        (mul_nonneg (hB1m R hR) hD2))
      (mul_nonneg (mul_nonneg (hB1m R hR) hA) hD2)
  have hM0le : M0 ≤ (B0m R + B1m R) * D := by
    have hD3le : D3 ≤ D := by
      dsimp only [D]
      exact first_le_four_term_sum D3 D2 A N hD2 hA hN
    have hrestle : D2 + A * D2 ≤ D := by
      dsimp only [D]
      exact middle_le_four_term_sum D3 D2 A N hD3 hN
    calc
      M0 = B0m R * D3 + B1m R * (D2 + A * D2) := by
        simp only [M0]
        ring
      _ ≤ B0m R * D + B1m R * D :=
        add_le_add
          (mul_le_mul_of_nonneg_left hD3le (hB0m R hR))
          (mul_le_mul_of_nonneg_left hrestle (hB1m R hR))
      _ = (B0m R + B1m R) * D := by ring
  have hMcD : covariantJetNormSq (I := I) (M := M) g 2 (McT - McU) ≤ M0 ^ 2 := by
    simpa only [McT, McU, M0] using
      hmcdp gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hfr3_le : fr ^ 3 ≤ FM ^ 2 := by
    dsimp only [FM]
    exact le_square_one_add (fr ^ 3)
  have hExT : covariantJetNormSq (I := I) (M := M) g 2 ExT ≤
      (SM R * (1 + A)) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ExT ≤
          fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 McT := by
        simpa only [ExT, fr] using DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotExtendIter_le (m := 2) g 0 3 3 McT
      _ ≤ fr ^ 3 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hMcT (pow_nonneg hfr 3)
      _ ≤ FM ^ 2 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr3_le (sq_nonneg _)
      _ = (SM R * (1 + A)) ^ 2 := by
        simp only [SM]
        simpa only [mul_assoc] using mul_sq_mul_sq FM (Bm R * (1 + A))
  have hExU : covariantJetNormSq (I := I) (M := M) g 2 ExU ≤
      (SM R * (1 + A)) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ExU ≤
          fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 McU := by
        simpa only [ExU, fr] using DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotExtendIter_le (m := 2) g 0 3 3 McU
      _ ≤ fr ^ 3 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hMcU (pow_nonneg hfr 3)
      _ ≤ FM ^ 2 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr3_le (sq_nonneg _)
      _ = (SM R * (1 + A)) ^ 2 := by
        simp only [SM]
        simpa only [mul_assoc] using mul_sq_mul_sq FM (Bm R * (1 + A))
  have hExD : covariantJetNormSq (I := I) (M := M) g 2 (ExT - ExU) ≤
      (DM R * D) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (ExT - ExU) =
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtendIter (I := I) (M := M) g 0 3 3 (McT - McU)) := by
        dsimp only [ExT, ExU]
        rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub]
      _ ≤ fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 (McT - McU) := by
        simpa only [fr] using DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotExtendIter_le (m := 2) g 0 3 3 (McT - McU)
      _ ≤ fr ^ 3 * M0 ^ 2 :=
        mul_le_mul_of_nonneg_left hMcD (pow_nonneg hfr 3)
      _ ≤ fr ^ 3 * ((B0m R + B1m R) * D) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM0le 2)
          (pow_nonneg hfr 3)
      _ ≤ FM ^ 2 * ((B0m R + B1m R) * D) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr3_le (sq_nonneg _)
      _ = (DM R * D) ^ 2 := by
        simp only [DM]
        simpa only [mul_assoc] using mul_sq_mul_sq FM ((B0m R + B1m R) * D)
  have hZ0T : covariantJetNormSq (I := I) (M := M) g 2 Z0T ≤ (S0 R) ^ 2 := by
    simpa only [Z0T, S0] using
      happ0 PrT Mo (FP * R) M1 (mul_nonneg hFP hR) hM1 hPrT hMo
  have hZ0D : covariantJetNormSq (I := I) (M := M) g 2 (Z0T - Z0U) ≤
      (D0 * D) ^ 2 := by
    have heq : Z0T - Z0U =
        ccOperatorFieldComp (I := I) (M := M) g 3 3 5 (PrT - PrU) Mo := by
      simp only [Z0T, Z0U, operatorFieldComposition_sub_left]
    rw [heq]
    have hraw := happ0 (PrT - PrU) Mo (FP * D) M1
      (mul_nonneg hFP hD) hM1 hPrD hMo
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 3 3 5 (PrT - PrU) Mo) ≤
        (C0 * (FP * D) * M1) ^ 2 := hraw
      _ = (D0 * D) ^ 2 := by
        simp only [D0]
        exact reassociate_four_factor_sq_left C0 FP M1 D
  have hZ1T : covariantJetNormSq (I := I) (M := M) g 2 Z1T ≤ (S1 R) ^ 2 := by
    simpa only [Z1T, S1] using
      happ1 T3T Z0T Bt3 (S0 R) hBt3 (hS0 R hR) hT3T hZ0T
  have hZ1D : covariantJetNormSq (I := I) (M := M) g 2 (Z1T - Z1U) ≤
      (D1 R * D) ^ 2 := by
    have hraw := hpair1 T3T T3U Z0T Z0U
      (Ct3 * D) Bt3 (S0 R) (D0 * D)
      (mul_nonneg hCt3 hD) hBt3 (hS0 R hR) (mul_nonneg hD0 hD)
      hT3D hT3U hZ0T hZ0D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z1T - Z1U) ≤
          (C1 * ((Ct3 * D) * S0 R + Bt3 * (D0 * D))) ^ 2 := by
        simpa only [Z1T, Z1U] using hraw
      _ = (D1 R * D) ^ 2 := by
        simp only [D1]
        simpa only [one_mul, mul_one] using
          mixed_pairing_scale_sq C1 Ct3 (S0 R) 1 D Bt3 D0
  have hZ2T : covariantJetNormSq (I := I) (M := M) g 2 Z2T ≤
      (S2 R * (1 + A)) ^ 2 := by
    have hraw := happ2 ExT Z1T (SM R * (1 + A)) (S1 R)
      (mul_nonneg (hSM R hR) h1A) (hS1 R hR) hExT hZ1T
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Z2T ≤
          (C2 * (SM R * (1 + A)) * S1 R) ^ 2 := by
        simpa only [Z2T] using hraw
      _ = (S2 R * (1 + A)) ^ 2 := by
        simp only [S2]
        exact reassociate_four_factor_sq_left C2 (SM R) (S1 R) (1 + A)
  have hZ2D : covariantJetNormSq (I := I) (M := M) g 2 (Z2T - Z2U) ≤
      (D2c R * (1 + A) * D) ^ 2 := by
    let u : ℝ := C2 *
      ((DM R * D) * S1 R + (SM R * (1 + A)) * (D1 R * D))
    let v : ℝ := D2c R * (1 + A) * D
    have hu : 0 ≤ u := by
      dsimp only [u]
      exact mul_nonneg hC2
        (add_nonneg (mul_nonneg (mul_nonneg (hDM R hR) hD) (hS1 R hR))
          (mul_nonneg (mul_nonneg (hSM R hR) h1A)
            (mul_nonneg (hD1 R hR) hD)))
    have huv : u ≤ v := by
      have hbase : DM R * S1 R ≤ DM R * S1 R * (1 + A) := by
        calc
          DM R * S1 R = DM R * S1 R * 1 := by ring
          _ ≤ DM R * S1 R * (1 + A) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA)
              (mul_nonneg (hDM R hR) (hS1 R hR))
      have hfirst : DM R * S1 R * D ≤ DM R * S1 R * (1 + A) * D :=
        mul_le_mul_of_nonneg_right hbase hD
      calc
        u = C2 * (DM R * S1 R * D + SM R * D1 R * (1 + A) * D) := by
          simp only [u]
          ring
        _ ≤ C2 * (DM R * S1 R * (1 + A) * D +
            SM R * D1 R * (1 + A) * D) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) hC2
        _ = v := by
          simp only [v, D2c]
          exact factor_common_product C2 (DM R * S1 R) (SM R * D1 R) (1 + A) D
    have hraw := hpair2 ExT ExU Z1T Z1U
      (DM R * D) (SM R * (1 + A)) (S1 R) (D1 R * D)
      (mul_nonneg (hDM R hR) hD) (mul_nonneg (hSM R hR) h1A)
      (hS1 R hR) (mul_nonneg (hD1 R hR) hD)
      hExD hExU hZ1T hZ1D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z2T - Z2U) ≤ u ^ 2 := by
        simpa only [Z2T, Z2U, u] using hraw
      _ ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
      _ = (D2c R * (1 + A) * D) ^ 2 := rfl
  have hZ3T : covariantJetNormSq (I := I) (M := M) g 2 Z3T ≤
      (S3 R * (1 + A)) ^ 2 := by
    have hT4T : covariantJetNormSq (I := I) (M := M) g 2 T4T ≤ Bt4 ^ 2 := by
      dsimp only [T4T]
      rw [covariantJetNormSq_reindexedPureTrace]
      exact ht4b T gT hTtie hTn
    have hraw := happ3 T4T Z2T Bt4 (S2 R * (1 + A))
      hBt4 (mul_nonneg (hS2 R hR) h1A) hT4T hZ2T
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Z3T ≤
          (C3 * Bt4 * (S2 R * (1 + A))) ^ 2 := by
        simpa only [Z3T] using hraw
      _ = (S3 R * (1 + A)) ^ 2 := by
        simp only [S3]
        exact reassociate_four_factor_sq_left' C3 Bt4 (S2 R) (1 + A)
  have hZ3D : covariantJetNormSq (I := I) (M := M) g 2 (Z3T - Z3U) ≤
      (D3c R * (1 + A) * D) ^ 2 := by
    have hraw := hpair3 T4T T4U Z2T Z2U
      (Ct4 * D) Bt4 (S2 R * (1 + A)) (D2c R * (1 + A) * D)
      (mul_nonneg hCt4 hD) hBt4 (mul_nonneg (hS2 R hR) h1A)
      (mul_nonneg (mul_nonneg (hD2c R hR) h1A) hD)
      hT4D hT4U hZ2T hZ2D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z3T - Z3U) ≤
          (C3 * ((Ct4 * D) * (S2 R * (1 + A)) +
            Bt4 * (D2c R * (1 + A) * D))) ^ 2 := by
        simpa only [Z3T, Z3U] using hraw
      _ = (D3c R * (1 + A) * D) ^ 2 := by
        simp only [D3c]
        exact mixed_pairing_scale_sq C3 Ct4 (S2 R) (1 + A) D Bt4 (D2c R)
  have hZ4D : covariantJetNormSq (I := I) (M := M) g 2 (Z4T - Z4U) ≤
      (D4c R * (1 + A) * D) ^ 2 := by
    have hraw := hpair4 T2T T2U Z3T Z3U
      (Ct2 * D) Bt2 (S3 R * (1 + A)) (D3c R * (1 + A) * D)
      (mul_nonneg hCt2 hD) hBt2 (mul_nonneg (hS3 R hR) h1A)
      (mul_nonneg (mul_nonneg (hD3c R hR) h1A) hD)
      hT2D hT2U hZ3T hZ3D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z4T - Z4U) ≤
          (C4 * ((Ct2 * D) * (S3 R * (1 + A)) +
            Bt2 * (D3c R * (1 + A) * D))) ^ 2 := by
        simpa only [Z4T, Z4U] using hraw
      _ = (D4c R * (1 + A) * D) ^ 2 := by
        simp only [D4c]
        exact mixed_pairing_scale_sq C4 Ct2 (S3 R) (1 + A) D Bt2 (D3c R)
  have hhalfT : lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gT g T σ = Z4T := by rfl
  have hhalfU : lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gU g U σ = Z4U := by rfl
  simpa only [hhalfT, hhalfU, B, D] using hZ4D

theorem exists_lieCorrectionZeroMixedConnectionDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gT g T -
            lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gU g U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρ, Bh, hρ, hBh, hhalf⟩ :=
    exists_lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 4 * Bh R
  refine ⟨ρ, B, hρ, fun R hR => mul_nonneg (by norm_num) (hBh R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let σ1 : Equiv.Perm (Fin 4) :=
    DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let σ2 : Equiv.Perm (Fin 4) :=
    lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let X : SmoothCcTensor g 3 2 :=
    lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gT g T σ1 -
      lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gU g U σ1
  let Y : SmoothCcTensor g 3 2 :=
    lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gT g T σ2 -
      lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gU g U σ2
  let S : ℝ := Bh R * (1 + A) * (D3 + D2 + A * D2 + N)
  have hS : 0 ≤ S :=
    mul_nonneg (mul_nonneg (hBh R hR) (add_nonneg (by norm_num) hA))
      (add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN)
  have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ S ^ 2 := by
    simpa only [X, S, σ1] using
      hhalf σ1 gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ hTn hUn
        R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ S ^ 2 := by
    simpa only [Y, S, σ2] using
      hhalf σ2 gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ hTn hUn
        R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hsum : covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤ (2 * S) ^ 2 := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) ≤
        2 * (S ^ 2 + S ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
      _ = (2 * S) ^ 2 := by ring
  have hsplit :
      lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gT g T -
          lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gU g U =
        (2 : ℝ) • (X + Y) := by
    simp only [lieCorrectionZeroMixedConnectionDerivativeCoefficient, X, Y, σ1, σ2]
    module
  rw [hsplit, covariantJetNormSq_smul]
  norm_num
  calc
    4 * covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        4 * (2 * S) ^ 2 := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
      simp only [B, S]
      ring

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_reindexCoefficientInputSlots covariantJetNormSq_smul)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev (metricConnectionDifferenceLoweredCoefficient)
open DifferentialGeometry.Analysis.Spectral (ccOperatorFieldComp ccTensorToHs pureTrace)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

private lemma le_square_one_add_vectorBundleDerivative (x : ℝ) :
    x ≤ (1 + x) ^ 2 := by
  nlinarith only [sq_nonneg x]

private lemma second_le_four_term_sum_vectorBundleDerivative
    (D3 D2 A N : ℝ) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hA : 0 ≤ A) (hN : 0 ≤ N) :
    D2 ≤ D3 + D2 + A * D2 + N := by
  nlinarith only [hD3, hN, mul_nonneg hA hD2]

private lemma first_le_four_term_sum_vectorBundleDerivative
    (D3 D2 A N : ℝ) (hD2 : 0 ≤ D2) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    D3 ≤ D3 + D2 + A * D2 + N := by
  nlinarith only [hD2, hN, mul_nonneg hA hD2]

private lemma middle_le_four_term_sum_vectorBundleDerivative
    (D3 D2 A N : ℝ) (hD3 : 0 ≤ D3) (hN : 0 ≤ N) :
    D2 + A * D2 ≤ D3 + D2 + A * D2 + N := by
  linarith only [hD3, hN]

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

private theorem exists_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_pairing_second_order_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ SM DM : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ SM R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ DM R) ∧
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
        (R A D2 D3 D : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D →
        D3 ≤ D → D2 + A * D2 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT) ≤
          (SM R * (1 + A)) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          (SM R * (1 + A)) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
            lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          (DM R * D) ^ 2 := by
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let fr : ℝ := Module.finrank ℝ E
  let SM : ℝ → ℝ := fun R => (1 + fr) * Bm R
  let DM : ℝ → ℝ := fun R => (1 + fr) * (B0m R + B1m R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hSM : ∀ R : ℝ, 0 ≤ R → 0 ≤ SM R := fun R hR =>
    mul_nonneg (add_nonneg (by norm_num) hfr) (hBm R hR)
  have hDM : ∀ R : ℝ, 0 ≤ R → 0 ≤ DM R := fun R hR =>
    mul_nonneg (add_nonneg (by norm_num) hfr)
      (add_nonneg (hB0m R hR) (hB1m R hR))
  refine ⟨SM, DM, hSM, hDM, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R A D2 D3 D hR hA hD2 hD3 hD hD3le hrestle
    hT2 hU2 hT3 hU3 hTU2 hTU3
  let M0 : ℝ := B0m R * D3 + B1m R * D2 + B1m R * A * D2
  have hM0 : 0 ≤ M0 := by
    dsimp only [M0]
    exact add_nonneg
      (add_nonneg (mul_nonneg (hB0m R hR) hD3)
        (mul_nonneg (hB1m R hR) hD2))
      (mul_nonneg (mul_nonneg (hB1m R hR) hA) hD2)
  have hM0le : M0 ≤ (B0m R + B1m R) * D := by
    calc
      M0 = B0m R * D3 + B1m R * (D2 + A * D2) := by
        simp only [M0]
        ring
      _ ≤ B0m R * D + B1m R * D :=
        add_le_add
          (mul_le_mul_of_nonneg_left hD3le (hB0m R hR))
          (mul_le_mul_of_nonneg_left hrestle (hB1m R hR))
      _ = (B0m R + B1m R) * D := by ring
  have hfr_le : fr ≤ (1 + fr) ^ 2 := le_square_one_add fr
  have hVmT : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT) ≤
      (SM R * (1 + A)) ^ 2 := by
    have hm := hmcdb gT T hT hTtie hδ_le hδ0 hδT
      R A hR hA hT2 hT3
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT) ≤
          fr * covariantJetNormSq (I := I) (M := M) g 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g) := by
        simpa only [fr] using covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gT
      _ ≤ fr * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hm hfr
      _ ≤ (1 + fr) ^ 2 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr_le (sq_nonneg _)
      _ = (SM R * (1 + A)) ^ 2 := by
        simp only [SM]
        ring
  have hVmU : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
      (SM R * (1 + A)) ^ 2 := by
    have hm := hmcdb gU U hU hUtie hδ_le hδ0 hδU
      R A hR hA hU2 hU3
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          fr * covariantJetNormSq (I := I) (M := M) g 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) := by
        simpa only [fr] using covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gU
      _ ≤ fr * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hm hfr
      _ ≤ (1 + fr) ^ 2 * (Bm R * (1 + A)) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr_le (sq_nonneg _)
      _ = (SM R * (1 + A)) ^ 2 := by
        simp only [SM]
        ring
  have hVmD : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
        lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤ (DM R * D) ^ 2 := by
    have hm := hmcdp gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT -
            lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU) ≤
          fr * covariantJetNormSq (I := I) (M := M) g 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
              metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g) := by
        simpa only [fr] using covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le (I := I) (M := M) g gT gU
      _ ≤ fr * M0 ^ 2 := by
        simpa only [M0] using mul_le_mul_of_nonneg_left hm hfr
      _ ≤ fr * ((B0m R + B1m R) * D) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hM0 hM0le 2) hfr
      _ ≤ (1 + fr) ^ 2 * ((B0m R + B1m R) * D) ^ 2 :=
        mul_le_mul_of_nonneg_right hfr_le (sq_nonneg _)
      _ = (DM R * D) ^ 2 := by
        simp only [DM]
        ring
  exact ⟨hVmT, hVmU, hVmD⟩

theorem exists_lieCorrectionZeroVectorBundleDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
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
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gT T -
            lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρt1p, hρt1p, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct1, Bt1, hCt1, hBt1, ht1p, ht1b⟩ := traceBounds 1
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2p, ht2b⟩ := traceBounds 2
  obtain ⟨ρcp, Cc, Bc, hρcp, hCc, hBc, hcp, hcb⟩ :=
    connectionDifferenceLowOrderOperator_h2_bounds hDim g
  obtain ⟨SM, DM, hSM, hDM, hvm⟩ :=
    exists_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_pairing_second_order_bounds (I := I) (M := M) hDim g
  obtain ⟨C0, hC0, happ0, hpair0⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 1 (Or.inr rfl)
  obtain ⟨C1, hC1, happ1, hpair1⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 1 1 (Or.inr rfl)
  obtain ⟨C2, hC2, happ2, hpair2⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 1 4 (Or.inr rfl)
  obtain ⟨C3, hC3, happ3, hpair3⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 4 2 (Or.inr rfl)
  let ρ : ℝ :=
    min ρt1p ρcp
  let S0 : ℝ := C0 * Bt1 * Bc
  let D0 : ℝ := C0 * (Ct1 * Bc + Bt1 * Cc)
  let S1 : ℝ → ℝ := fun R => C1 * R * S0
  let D1 : ℝ → ℝ := fun R => C1 * (S0 + R * D0)
  let S2 : ℝ → ℝ := fun R => C2 * SM R * S1 R
  let D2c : ℝ → ℝ := fun R => C2 * (DM R * S1 R + SM R * D1 R)
  let D3c : ℝ → ℝ := fun R => C3 * (Ct2 * S2 R + Bt2 * D2c R)
  let B : ℝ → ℝ := fun R => 2 * D3c R
  have hρ : 0 < ρ :=
    lt_min hρt1p hρcp
  have hS0 : 0 ≤ S0 := mul_nonneg (mul_nonneg hC0 hBt1) hBc
  have hD0 : 0 ≤ D0 :=
    mul_nonneg hC0
      (add_nonneg (mul_nonneg hCt1 hBc) (mul_nonneg hBt1 hCc))
  have hS1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S1 R := fun R hR =>
    mul_nonneg (mul_nonneg hC1 hR) hS0
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := fun R hR =>
    mul_nonneg hC1 (add_nonneg hS0 (mul_nonneg hR hD0))
  have hS2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2 R := fun R hR =>
    mul_nonneg (mul_nonneg hC2 (hSM R hR)) (hS1 R hR)
  have hD2c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D2c R := fun R hR =>
    mul_nonneg hC2
      (add_nonneg (mul_nonneg (hDM R hR) (hS1 R hR))
        (mul_nonneg (hSM R hR) (hD1 R hR)))
  have hD3c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D3c R := fun R hR =>
    mul_nonneg hC3
      (add_nonneg (mul_nonneg hCt2 (hS2 R hR))
        (mul_nonneg hBt2 (hD2c R hR)))
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := fun R hR =>
    mul_nonneg (by norm_num) (hD3c R hR)
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have h1A : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hNle : N ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_left
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
  have hD2le : D2 ≤ D := by
    dsimp only [D]
    exact second_le_four_term_sum D3 D2 A N hD3 hD2 hA hN
  have hTtrace := hTn.trans (min_le_left ρt1p ρcp)
  have hUtrace := hUn.trans (min_le_left ρt1p ρcp)
  have hTconn := hTn.trans (min_le_right ρt1p ρcp)
  have hUconn := hUn.trans (min_le_right ρt1p ρcp)
  let TrT : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gT 1 (Equiv.refl _)
  let TrU : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gU 1 (Equiv.refl _)
  let CnT : SmoothCcTensor g 3 3 :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT
  let CnU : SmoothCcTensor g 3 3 :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU
  let Rt : SmoothCcTensor g 1 1 :=
    cometricRaiseSlot0Field (I := I) (M := M) g 0 T
  let Ru : SmoothCcTensor g 1 1 :=
    cometricRaiseSlot0Field (I := I) (M := M) g 0 U
  let VmT : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gT
  let VmU : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gU
  let LvT : SmoothCcTensor g 4 2 := reindexedCometricDoubleTrace (I := I) (M := M) g gT
  let LvU : SmoothCcTensor g 4 2 := reindexedCometricDoubleTrace (I := I) (M := M) g gU
  let Z0T : SmoothCcTensor g 3 1 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 1 TrT CnT
  let Z0U : SmoothCcTensor g 3 1 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 1 TrU CnU
  let Z1T : SmoothCcTensor g 3 1 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 1 1 Rt Z0T
  let Z1U : SmoothCcTensor g 3 1 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 1 1 Ru Z0U
  let Z2T : SmoothCcTensor g 3 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 1 4 VmT Z1T
  let Z2U : SmoothCcTensor g 3 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 1 4 VmU Z1U
  let Z3T : SmoothCcTensor g 3 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 4 2 LvT Z2T
  let Z3U : SmoothCcTensor g 3 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 4 2 LvU Z2U
  have hTrT : covariantJetNormSq (I := I) (M := M) g 2 TrT ≤ Bt1 ^ 2 := by
    dsimp only [TrT]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht1b T gT hTtie hTtrace
  have hTrU : covariantJetNormSq (I := I) (M := M) g 2 TrU ≤ Bt1 ^ 2 := by
    dsimp only [TrU]
    rw [covariantJetNormSq_reindexedPureTrace]
    exact ht1b U gU hUtie hUtrace
  have hTrD : covariantJetNormSq (I := I) (M := M) g 2 (TrT - TrU) ≤
      (Ct1 * D) ^ 2 := by
    have hraw := ht1p T U gT gU hTtie hUtie hTtrace hUtrace
    have hmul : Ct1 * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Ct1 * D :=
      (mul_le_mul_of_nonneg_left hTUn hCt1).trans
        (mul_le_mul_of_nonneg_left hNle hCt1)
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (TrT - TrU) =
          covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace g gT 1 -
              pureTrace g gU 1) := by
        dsimp only [TrT, TrU]
        rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
      _ ≤ (Ct1 * ‖ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) (T - U)‖) ^ 2 := hraw
      _ ≤ (Ct1 * D) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCt1 (norm_nonneg _)) hmul 2
  have hCnT : covariantJetNormSq (I := I) (M := M) g 2 CnT ≤ Bc ^ 2 := by
    simpa only [CnT] using hcb T gT hTtie hTconn
  have hCnU : covariantJetNormSq (I := I) (M := M) g 2 CnU ≤ Bc ^ 2 := by
    simpa only [CnU] using hcb U gU hUtie hUconn
  have hCnD : covariantJetNormSq (I := I) (M := M) g 2 (CnT - CnU) ≤
      (Cc * D) ^ 2 := by
    have hraw := hcp T U gT gU hTtie hUtie hTconn hUconn
    have hmul : Cc * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Cc * D :=
      (mul_le_mul_of_nonneg_left hTUn hCc).trans
        (mul_le_mul_of_nonneg_left hNle hCc)
    exact hraw.trans
      (pow_le_pow_left₀ (mul_nonneg hCc (norm_nonneg _)) hmul 2)
  have hRt : covariantJetNormSq (I := I) (M := M) g 2 Rt ≤ R ^ 2 := by
    simpa only [Rt, covariantJetNormSq_cometricRaiseSlot0Field] using hT2
  have hRu : covariantJetNormSq (I := I) (M := M) g 2 Ru ≤ R ^ 2 := by
    simpa only [Ru, covariantJetNormSq_cometricRaiseSlot0Field] using hU2
  have hRd : covariantJetNormSq (I := I) (M := M) g 2 (Rt - Ru) ≤ D ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Rt - Ru) =
          covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
        dsimp only [Rt, Ru]
        rw [← cometricRaiseSlot0Field_zero_sub, covariantJetNormSq_cometricRaiseSlot0Field]
      _ ≤ D2 ^ 2 := hTU2
      _ ≤ D ^ 2 := pow_le_pow_left₀ hD2 hD2le 2
  have hD3le : D3 ≤ D := by
    dsimp only [D]
    exact first_le_four_term_sum D3 D2 A N hD2 hA hN
  have hrestle : D2 + A * D2 ≤ D := by
    dsimp only [D]
    exact middle_le_four_term_sum D3 D2 A N hD3 hN
  obtain ⟨hVmT, hVmU, hVmD⟩ :=
    hvm gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
      R A D2 D3 D hR hA hD2 hD3 hD hD3le hrestle
      hT2 hU2 hT3 hU3 hTU2 hTU3
  have hLvU : covariantJetNormSq (I := I) (M := M) g 2 LvU ≤ Bt2 ^ 2 := by
    dsimp only [LvU]
    rw [reindexedCometricDoubleTrace_eq_pureTrace]
    exact ht2b U gU hUtie hUtrace
  have hLvD : covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) ≤
      (Ct2 * D) ^ 2 := by
    have hraw := ht2p T U gT gU hTtie hUtie hTtrace hUtrace
    have hmul : Ct2 * ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖ ≤ Ct2 * D :=
      (mul_le_mul_of_nonneg_left hTUn hCt2).trans
        (mul_le_mul_of_nonneg_left hNle hCt2)
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) =
          covariantJetNormSq (I := I) (M := M) g 2
            (pureTrace g gT 2 -
              pureTrace g gU 2) := by
        dsimp only [LvT, LvU]
        rw [reindexedCometricDoubleTrace_eq_pureTrace, reindexedCometricDoubleTrace_eq_pureTrace]
      _ ≤ (Ct2 * ‖ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) (T - U)‖) ^ 2 := hraw
      _ ≤ (Ct2 * D) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCt2 (norm_nonneg _)) hmul 2
  have hZ0T : covariantJetNormSq (I := I) (M := M) g 2 Z0T ≤ S0 ^ 2 := by
    simpa only [Z0T, S0] using
      happ0 TrT CnT Bt1 Bc hBt1 hBc hTrT hCnT
  have hZ0D : covariantJetNormSq (I := I) (M := M) g 2 (Z0T - Z0U) ≤
      (D0 * D) ^ 2 := by
    have hraw := hpair0 TrT TrU CnT CnU
      (Ct1 * D) Bt1 Bc (Cc * D)
      (mul_nonneg hCt1 hD) hBt1 hBc (mul_nonneg hCc hD)
      hTrD hTrU hCnT hCnD
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z0T - Z0U) ≤
          (C0 * ((Ct1 * D) * Bc + Bt1 * (Cc * D))) ^ 2 := by
        simpa only [Z0T, Z0U] using hraw
      _ = (D0 * D) ^ 2 := by
        apply congrArg (fun x : ℝ => x ^ 2)
        simp only [D0]
        ring
  have hZ1T : covariantJetNormSq (I := I) (M := M) g 2 Z1T ≤ (S1 R) ^ 2 := by
    simpa only [Z1T, S1] using
      happ1 Rt Z0T R S0 hR hS0 hRt hZ0T
  have hZ1D : covariantJetNormSq (I := I) (M := M) g 2 (Z1T - Z1U) ≤
      (D1 R * D) ^ 2 := by
    have hraw := hpair1 Rt Ru Z0T Z0U D R S0 (D0 * D)
      hD hR hS0 (mul_nonneg hD0 hD) hRd hRu hZ0T hZ0D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z1T - Z1U) ≤
          (C1 * (D * S0 + R * (D0 * D))) ^ 2 := by
        simpa only [Z1T, Z1U] using hraw
      _ = (D1 R * D) ^ 2 := by
        apply congrArg (fun x : ℝ => x ^ 2)
        simp only [D1]
        ring
  have hZ2T : covariantJetNormSq (I := I) (M := M) g 2 Z2T ≤
      (S2 R * (1 + A)) ^ 2 := by
    have hraw := happ2 VmT Z1T (SM R * (1 + A)) (S1 R)
      (mul_nonneg (hSM R hR) h1A) (hS1 R hR) hVmT hZ1T
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Z2T ≤
          (C2 * (SM R * (1 + A)) * S1 R) ^ 2 := by
        simpa only [Z2T] using hraw
      _ = (S2 R * (1 + A)) ^ 2 := by
        apply congrArg (fun x : ℝ => x ^ 2)
        simp only [S2]
        ring
  have hZ2D : covariantJetNormSq (I := I) (M := M) g 2 (Z2T - Z2U) ≤
      (D2c R * (1 + A) * D) ^ 2 := by
    let u : ℝ := C2 *
      ((DM R * D) * S1 R + (SM R * (1 + A)) * (D1 R * D))
    let v : ℝ := D2c R * (1 + A) * D
    have hu : 0 ≤ u := by
      dsimp only [u]
      exact mul_nonneg hC2
        (add_nonneg (mul_nonneg (mul_nonneg (hDM R hR) hD) (hS1 R hR))
          (mul_nonneg (mul_nonneg (hSM R hR) h1A)
            (mul_nonneg (hD1 R hR) hD)))
    have huv : u ≤ v := by
      have hfirst : DM R * S1 R * D ≤ DM R * S1 R * (1 + A) * D := by
        have hbase : DM R * S1 R ≤ DM R * S1 R * (1 + A) := by
          calc
            DM R * S1 R = DM R * S1 R * 1 := by ring
            _ ≤ DM R * S1 R * (1 + A) :=
              mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right hA)
                (mul_nonneg (hDM R hR) (hS1 R hR))
        exact mul_le_mul_of_nonneg_right hbase hD
      calc
        u = C2 * (DM R * S1 R * D + SM R * D1 R * (1 + A) * D) := by
          simp only [u]
          ring
        _ ≤ C2 * (DM R * S1 R * (1 + A) * D +
            SM R * D1 R * (1 + A) * D) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) hC2
        _ = v := by simp only [v, D2c]; ring
    have hraw := hpair2 VmT VmU Z1T Z1U
      (DM R * D) (SM R * (1 + A)) (S1 R) (D1 R * D)
      (mul_nonneg (hDM R hR) hD) (mul_nonneg (hSM R hR) h1A)
      (hS1 R hR) (mul_nonneg (hD1 R hR) hD)
      hVmD hVmU hZ1T hZ1D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z2T - Z2U) ≤ u ^ 2 := by
        simpa only [Z2T, Z2U, u] using hraw
      _ ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
      _ = (D2c R * (1 + A) * D) ^ 2 := rfl
  have hZ3D : covariantJetNormSq (I := I) (M := M) g 2 (Z3T - Z3U) ≤
      (D3c R * (1 + A) * D) ^ 2 := by
    have hraw := hpair3 LvT LvU Z2T Z2U
      (Ct2 * D) Bt2 (S2 R * (1 + A)) (D2c R * (1 + A) * D)
      (mul_nonneg hCt2 hD) hBt2 (mul_nonneg (hS2 R hR) h1A)
      (mul_nonneg (mul_nonneg (hD2c R hR) h1A) hD)
      hLvD hLvU hZ2T hZ2D
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (Z3T - Z3U) ≤
          (C3 * ((Ct2 * D) * (S2 R * (1 + A)) +
            Bt2 * (D2c R * (1 + A) * D))) ^ 2 := by
        simpa only [Z3T, Z3U] using hraw
      _ = (D3c R * (1 + A) * D) ^ 2 := by
        apply congrArg (fun x : ℝ => x ^ 2)
        simp only [D3c]
        ring
  have hcoreT : lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gT T = Z3T := by rfl
  have hcoreU : lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gU U = Z3U := by rfl
  have hvb :
      lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gT T -
          lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gU U =
        (2 : ℝ) • (Z3T - Z3U) := by
    simp only [lieCorrectionZeroVectorBundleDerivativeCoefficient, hcoreT, hcoreU]
    module
  rw [hvb, covariantJetNormSq_smul]
  norm_num
  calc
    4 * covariantJetNormSq (I := I) (M := M) g 2 (Z3T - Z3U) ≤
        4 * (D3c R * (1 + A) * D) ^ 2 :=
      mul_le_mul_of_nonneg_left hZ3D (by norm_num)
    _ = (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
      apply congrArg (fun x : ℝ => x ^ 2)
      simp only [B, D]
      ring

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
end
end
end
end
end
