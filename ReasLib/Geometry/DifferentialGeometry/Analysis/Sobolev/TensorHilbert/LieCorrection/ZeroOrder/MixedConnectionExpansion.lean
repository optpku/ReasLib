/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.Splitting

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators
open DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem reindexedPureTrace_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) :
    (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexedPureTrace g₀ g₁ p σ).toSection x) =
      lieCorrectionZeroTraceStep (I := I) g₁ p σ x := by
  apply ContinuousLinearMap.ext
  intro D
  rw [show
      ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
        (reindexedPureTrace g₀ g₁ p σ).toSection x) D) =
        reindexCoefficientInputSlotsFiber (I := I) (p + 2) p σ x
          (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
            (pureTrace g₀ g₁ p).toSection x) D from rfl]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) (p + 2) p σ x _ D,
    pureTrace_toSection (I := I) (M := M) g₀ g₁ p x,
    lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma RicciDeTurckPairing.metricConnectionDifferenceLoweredCoefficient_apply_unitTensor
    (g gm gB : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB).toSection x)
        (unitTensor (I := I) (M := M) x) =
      metricConnectionDifferenceLoweredFib (I := I) gm gm gB x := by
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB).toSection x)
          (unitTensor (I := I) (M := M) x) =
        (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (metricConnectionDifferenceLoweredFib (I := I) gm gm gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]

def lieCorrectionZeroMixedConnectionHalfExpansion (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 σlast)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4
      (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB))
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
          (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g₀ 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)))))

def lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lieCorrectionZeroMixedConnection_trace_output_swap (g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (x : M) (Z : Tensor0SSpace 4 I x) :
    DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x
      (lieCorrectionZeroTraceStep (I := I) g₁ 2 σ x Z) =
    lieCorrectionZeroTraceStep (I := I) g₁ 2 (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * σ) x Z := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show lieCorrectionZeroTraceStep (I := I) g₁ 2 σ x Z =
      cometricDoubleTraceFib (I := I) g₁ 2 x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 σ x Z) from rfl]
  rw [show lieCorrectionZeroTraceStep (I := I) g₁ 2 (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * σ) x Z =
      cometricDoubleTraceFib (I := I) g₁ 2 x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * σ) x Z) from rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 2 x,
    cometricDoubleTraceFib_toModel (I := I) g₁ 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x),
    modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 4 σ x Z,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 4 (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * σ) x Z,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  have hpt : ∀ t : Fin 4,
      (Fin.cons (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (Fin.cons ((Module.finBasis ℝ E) k)
          (fun j : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) j))) : Fin 4 → E) t =
      (Fin.cons (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (Fin.cons ((Module.finBasis ℝ E) k) w) : Fin 4 → E) (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation t) := by
    intro t
    fin_cases t <;> rfl
  rw [hpt (σ i)]
  rfl

def lieCorrectionZeroMixedConnectionExpansion (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  (2 : ℝ) •
    (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieCorrectionZeroMixedConnectionHalfExpansion_apply (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB σlast).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ 2 σlast x
      (lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x)
          (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
              (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D)))) := by
  simp only [lieCorrectionZeroMixedConnectionHalfExpansion, operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  rw [slotExtendIter_zero_apply g₀ 2 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) x D, cast_eq]
  rw [RicciDeTurckPairing.metricConnectionDifferenceLoweredCoefficient_apply_unitTensor
    (I := I) (M := M) g₀ g₁ g₀ x]
  rw [show
      (show Tensor0SSpace 5 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).toSection x)
          (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D) =
      lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D) from
    congrFun (congrArg DFunLike.coe
      (reindexedPureTrace_toSection (I := I) (M := M) g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x)) _]
  rw [slotExtendIter_zero_apply g₀ 3 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB) x _, cast_eq]
  rw [RicciDeTurckPairing.metricConnectionDifferenceLoweredCoefficient_apply_unitTensor
    (I := I) (M := M) g₀ g₁ gB x]
  rw [show
      (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).toSection x)
          (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x)
            (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
              (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
                (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D))) =
      lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x)
          (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
              (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D))) from
    congrFun (congrArg DFunLike.coe
      (reindexedPureTrace_toSection (I := I) (M := M) g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x)) _]
  exact congrFun (congrArg DFunLike.coe
    (reindexedPureTrace_toSection (I := I) (M := M) g₀ g₁ 2 σlast x)) _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieCorrectionZeroMixedConnectionExpansion_apply (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g₀ g₁ gB).toSection x) D =
      lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ gB x D := by
  have h₁ :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g₀ g₁ gB).toSection x) D =
      (2 : ℝ) •
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
            lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne).toSection x) D +
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)).toSection x) D) := rfl
  rw [h₁]
  rw [lieCorrectionZeroMixedConnectionHalfExpansion_apply (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x D]
  rw [lieCorrectionZeroMixedConnectionHalfExpansion_apply (I := I) (M := M) g₀ g₁ gB
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) x D]
  rw [← lieCorrectionZeroMixedConnection_trace_output_swap (I := I) (M := M) g₁ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x _]
  rw [show lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ gB x D =
      (2 : ℝ) • (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ gB x D +
        DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x
          (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ gB x D)) from by
    rw [lieCorrectionZeroMixedConnectionFib, smul_apply,
      add_apply, ContinuousLinearMap.comp_apply]]
  apply congrArg (fun Z : Tensor0SSpace 2 I x ↦ (2 : ℝ) • Z)
  apply congrArg₂ (fun A B : Tensor0SSpace 2 I x ↦ A + B)
  · simp only [lieCorrectionZeroMixedConnectionHalfFib,
      ContinuousLinearMap.comp_apply]
  · apply congrArg
    simp only [lieCorrectionZeroMixedConnectionHalfFib,
      ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnection_eq_expansion (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB =
      lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g₀ g₁ gB := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ gB x D = _
  exact (lieCorrectionZeroMixedConnectionExpansion_apply (I := I) (M := M) g₀ g₁ gB x D).symm

def lieCorrectionZeroMixedConnectionBackgroundDifferenceCoefficient (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 3 :=
  metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB -
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀

def lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 σ)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4
      (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3
          (lieCorrectionZeroMixedConnectionBackgroundDifferenceCoefficient (I := I) (M := M) g₀ g₁ gB))
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
          (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g₀ 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)))))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionHalfExpansion_sub_eq_backgroundDifferenceHalfExpansion
    (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB σ -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ σ =
      lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g₀ g₁ gB σ := by
  unfold lieCorrectionZeroMixedConnectionHalfExpansion lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion lieCorrectionZeroMixedConnectionBackgroundDifferenceCoefficient
  rw [← operatorFieldComposition_sub_right, ← operatorFieldComposition_sub_right,
    ← operatorFieldComposition_sub_left,
    ← DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnection_sub_reference_eq_backgroundDifferenceExpansion
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g₀ =
      (2 : ℝ) •
        (lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g₀ g₁ gB
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g₀ g₁ gB,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g₀ g₁ g₀]
  have h0 := lieCorrectionZeroMixedConnectionHalfExpansion_sub_eq_backgroundDifferenceHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have h1 := lieCorrectionZeroMixedConnectionHalfExpansion_sub_eq_backgroundDifferenceHalfExpansion (I := I) (M := M) g₀ g₁ gB
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  simp only [lieCorrectionZeroMixedConnectionExpansion]
  rw [show
      (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) -
        (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) =
        (2 : ℝ) •
          ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
            (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) by module,
    h0, h1]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
