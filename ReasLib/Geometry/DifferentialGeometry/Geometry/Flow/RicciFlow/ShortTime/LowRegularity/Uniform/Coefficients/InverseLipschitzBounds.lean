/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.InverseSecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.Morrey
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.UniformBochner

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev
  (inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc inverseMetricDifferenceSlotCoefficient_sub
   iteratedCovGrad iteratedCovGrad_zero
   covariantJetNormSq covariantJetNormSq_slotInsertEndoCc_le
   covariantJetNormSq_add_le covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le_sq
   norm_le_of_pointwise_fiberNormSq_bound_rs)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp ccTensorToHs metricComparisonEndomorphismField inverseMetricDifferenceSlotCoefficient iteratedCovGrad_add
   iteratedCovGrad_neg)
open DifferentialGeometry.Analysis.Spectral
  (h2CovsumC h2CovsumC_nonneg IsCurvAction0 covsum_hs_two)
open DifferentialGeometry.Analysis.Spectral
  (metricComparisonEndomorphismField_eq_diff_add_self iteratedCovGrad_slotInsert_self_eq_zero
   sharpFlatEndoCc_eq_slotInsert)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc slotInsertEndoCc_add)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem idSlotJet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤
      27 * ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
  have h0 : ‖slotInsertEndoCc g 0 (metricComparisonEndomorphismField g g)‖ ^ 2 ≤
      9 * ((riemannianVolumeMeasure I M g) Set.univ).toReal := by
    refine norm_le_of_pointwise_fiberNormSq_bound_rs g 1 1 _ _ (fun x => ?_)
    rw [← sharpFlatEndoCc_eq_slotInsert g g]
    have h := riemannianFiberNormSq_idEndo_le g x
    rw [hDim] at h
    norm_num at h
    exact h
  have h := covariantJetNormSq_slotInsertEndoCc_le g 1 2 (metricComparisonEndomorphismField g g)
  refine h.trans ?_
  rw [hDim, covariantJetNormSq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedCovGrad_zero, Nat.reduceAdd]
  rw [iteratedCovGrad_slotInsert_self_eq_zero g 0,
    iteratedCovGrad_slotInsert_self_eq_zero g 1]
  norm_num
  linarith

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem fullSlotSplit (g gm : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g gm) =
      inverseMetricDifferenceSlotCoefficient (I := I) g gm +
        slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g) := by
  rw [metricComparisonEndomorphismField_eq_diff_add_self g gm g,
    slotInsertEndoCc_add,
    inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gm]

theorem invCoeff_h2_lip_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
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
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                  inverseMetricDifferenceSlotCoefficient (I := I) g gU).toSection x) ≤
              (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
                (T - U)‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                  inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤
              (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
                (T - U)‖) ^ 2 := by
  classical
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Cmul, hCmul, hmul⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 2 2
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hΛ 2 2
  let Ch : ℝ := h2CovsumC Kcurv.rankTwo
  let vol : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let Cp : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 1) * Ch
  let Z : ℝ := 2 * ((Cinv * ρ) ^ 2 + 27 * vol)
  let A : ℝ := Real.sqrt Z
  let C0 : ℝ := Cmul ^ 2 * Cp * A ^ 2
  let C : ℝ := (Cpt + 1) * C0
  have hCh : 0 ≤ Ch := by
    dsimp only [Ch]; exact h2CovsumC_nonneg Kcurv.rankTwo
  have hvol : 0 ≤ vol := by
    dsimp only [vol]
    exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = Z := by simpa only [A] using Real.sq_sqrt hZ
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (add_nonneg hCpt (by norm_num)) hC0
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T U gT gU hTtie hUtie hT hU
  have hact : IsCurvAction0 (I := I) (M := M) g 2 Kcurv.rankTwo :=
    (hKcurv.bounds g hEq hjet).1
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hvolg : ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤
      vol := by
    simpa only [vol] using
      (volumeReal_cross (I := I) (M := M) gBase g hEq).1
  let NT : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let NU : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hNT : 0 ≤ NT := norm_nonneg _
  have hNU : 0 ≤ NU := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hid : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤ 27 * vol := by
    refine (idSlotJet (I := I) (M := M) hDim g).trans ?_
    exact mul_le_mul_of_nonneg_left hvolg (by norm_num)
  have hfull : ∀ gm : SmoothRiemannianMetric I M,
      ∀ W : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ ≤ ρ →
      (∀ (y : M) (v w : TangentSpace I y),
        gm.inner y v w =
          g.inner y v w + ccTensorBilinSymm (I := I) g W y v w) →
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 2 2 j
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))‖ ^ 2) ≤ A ^ 2 := by
    intro gm W hW hWtie
    rw [fullSlotSplit (I := I) (M := M) g gm]
    have hdiff := (hinv g hEq hjet W gm hW hWtie).2
    calc
      _ ≤ 2 * ((∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g gm)‖ ^ 2) +
          ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 2 2 j
              (slotInsertEndoCc (I := I) (M := M) g 1
                (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) :=
        covariantJetNormSq_add_le g 2 _ _
      _ ≤ 2 * ((Cinv * ρ) ^ 2 + 27 * vol) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hid) (by norm_num)
        refine hdiff.trans ?_
        exact pow_le_pow_left₀
          (mul_nonneg hCinv (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hW hCinv) 2
      _ = A ^ 2 := by rw [hAsq]
  have hfullT := hfull gT T hT hTtie
  have hfullU := hfull gU U hU hUtie
  have hpert : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (symmRaiseEndo (I := I) (M := M) g (T - U)))‖ ^ 2) ≤
      (Cp * N) ^ 2 := by
    have hsum : ∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ≤ Ch * N := by
      simpa only [Ch, N] using
        (covsum_hs_two (I := I) (M := M) g 2 hact (T - U))
    have hsq : (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ^ 2) ≤ (Ch * N) ^ 2 :=
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hsum 2)
    rw [show Cp * N = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 1) * (Ch * N) from mul_assoc _ _ _]
    exact covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le_sq g 1 2 (T - U) hsq
  have hMid : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (symmRaiseEndo (I := I) (M := M) g (T - U)))
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gT)))‖ ^ 2) ≤
      (Cmul * (Cp * N) * A) ^ 2 :=
    hmul g hEq hjet1 hjet2 _ _ (Cp * N) A
      (mul_nonneg hCp hN) hA hpert hfullT
  have hOut : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU))
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (symmRaiseEndo (I := I) (M := M) g (T - U)))
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT))))‖ ^ 2) ≤
      (C0 * N) ^ 2 := by
    have h := hmul g hEq hjet1 hjet2 _ _ A (Cmul * (Cp * N) * A) hA
      (mul_nonneg (mul_nonneg hCmul (mul_nonneg hCp hN)) hA) hfullU hMid
    refine h.trans (le_of_eq ?_)
    dsimp only [C0]
    ring
  have hD : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤ (C0 * N) ^ 2 := by
    rw [inverseMetricDifferenceSlotCoefficient_sub (I := I) (M := M) g gT gU T U hTtie hUtie]
    simpa only [iteratedCovGrad_neg, norm_neg] using hOut
  have hC0C : C0 ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hCpt hC0]
  have hCptC : Cpt * C0 ≤ C := by
    dsimp only [C]
    nlinarith
  refine ⟨?_, ?_⟩
  · intro x
    have hpt := hpoint g hEq hjet1 hjet2
      (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
        inverseMetricDifferenceSlotCoefficient (I := I) g gU) x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU).toSection x) ≤
          Cpt ^ 2 * (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) := hpt
      _ ≤ Cpt ^ 2 * (C0 * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg Cpt)
      _ = (Cpt * C0 * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCpt hC0) hN)
          (mul_le_mul_of_nonneg_right hCptC hN) 2
  · refine hD.trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hC0 hN)
      (mul_le_mul_of_nonneg_right hC0C hN) 2

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
