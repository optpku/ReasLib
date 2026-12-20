/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.JetTower

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)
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

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (metricCauchySchwarzBound
    ccTensorBilinSymm smoothCcTensorBilinForm ccTensorBilinSymm_smul
      ccTensorBilinSymm_zero_apply ccTensorBilin_apply
      ccTensorModel
    ccTensorMultilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma flatTermVec_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₀ kind x om v0 = 0 := by
  have hcd : PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x = 0 := by
    rw [PDE.DeTurck.connectionDifference_self]; rfl
  cases kind with
  | true =>
      simp only [flatTermVec, ite_true, hcd, zero_apply, neg_zero]
  | false =>
      simp only [flatTermVec, ite_eq_right (by decide : ¬ (false = true)), hcd]
      simp

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma flatTermFib_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) :
    flatTermFib (I := I) g₀ g₀ kind x = (0 : TensorRSSpace 1 2 I x) := by
  apply tensorRSSpace_ext 1 2 x
  intro om
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (0 : TensorRSSpace 1 2 I x)) om = (0 : Tensor0SSpace 2 I x) from rfl]
  rw [flatTermFib_apply]
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval (flatTermPairing (I := I) g₀ g₀ kind x om) YZ =
    Tensor0SSpace.eval 0 YZ
  rw [Tensor0SSpace.eval_eq, flatTermPairing_apply, flatTermVec_self_eq_zero, map_zero]
  rw [Tensor0SSpace.eval_zero, zero_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma flatTermCc_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) :
    flatTermCc (I := I) g₀ g₀ kind = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [flatTermCc_toSection, flatTermFib_self_eq_zero]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGrad_sharpFlatEndoCc_self_eq_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₀) = 0 := by
  rw [covGrad_sharpFlatEndoCc_eq_terms (I := I) g₀ g₀]
  rw [flatTermCc_self_eq_zero, flatTermCc_self_eq_zero, add_zero]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGrad_zero_tensor (g₀ : SmoothRiemannianMetric I M) (r s m : ℕ) :
    iteratedCovGrad (I := I) g₀ r s m (0 : SmoothCcTensor g₀ r s) = 0 := by
  induction m with
  | zero => rw [iteratedCovGrad_zero]
  | succ m ih => rw [iteratedCovGrad_succ, ih, covGrad_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cotangentToDual_cometricRaiseSlot0_eq (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w := by
  rw [cotangentToDual_apply]
  rw [cometricRaiseSlot0Field_toSection]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
      Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (unitTensor (I := I) (M := M) x)))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from
    (Tensor0SSpace.toModel_apply_tangent _ _).symm]
  rw [Tensor0SBundle.toModel_interiorProduct_apply (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
        (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
      (unitTensor (I := I) (M := M) x))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)]
  rw [← smoothCcTensorBilinForm_ccTensor02Symm, ← unitModel_eq_ccTensorBilin, unitModel]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma omRecoverEndoCc_eq_idEndo_add_raise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    omRecoverEndoCc (I := I) g₀ g₁ =
      sharpFlatEndoCc (I := I) g₀ g₀ +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  rw [show (sharpFlatEndoCc (I := I) g₀ g₀ +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x =
      (sharpFlatEndoCc (I := I) g₀ g₀).toSection x +
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        ((sharpFlatEndoCc (I := I) g₀ g₀).toSection x +
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)) om =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) g₀ g₀).toSection x) om +
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om from rfl]
  have hL : (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (omRecoverEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) := by
    rw [omRecoverEndoCc_toSection]; rfl
  have hS : (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g₀ g₀).toSection x) om =
      g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₀ x om) := by
    rw [sharpFlatEndoCc_toSection]; rfl
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [show cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) g₀ g₀).toSection x) om +
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) g₀ g₀).toSection x) om) w +
        cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w from by
    rw [← cotangentToDualLinear_apply, ← cotangentToDualLinear_apply,
      ← cotangentToDualLinear_apply, map_add, LinearMap.add_apply]]
  rw [hL, cotangentToDual_g0FlatCLM]
  rw [hS, cotangentToDual_g0FlatCLM]
  rw [cotangentToDual_cometricRaiseSlot0_eq]
  rw [htie]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_idEndo_le (g₀ : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₀).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 := by
  have htie0 : ∀ (y : M) (v w : TangentSpace I y),
      g₀.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) y v w := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply, add_zero]
  have hbnd : metricCauchySchwarzBound (I := I) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) 0 := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply]
    simp
  have hb := riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one (I := I) g₀ (δ₀ := 0)
    (by norm_num : (0 : ℝ) < 1) g₀ (0 : SmoothCcTensor g₀ 0 2) htie0
    (le_refl (0 : ℝ)) (le_refl 0) hbnd x
  have hsimp : (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - (0 : ℝ))) ^ 2 =
      (Module.finrank ℝ E : ℝ) ^ 2 := by norm_num
  rw [hsimp] at hb
  exact hb

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_omRecoverEndoCc_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2) :
    ∀ i : ℕ, i ≤ a → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 1 i
            (omRecoverEndoCc (I := I) g₀ g₁)).toSection x) ≤
        2 * (Module.finrank ℝ E : ℝ) ^ 2 + 2 * R ^ 2 := by
  intro i hi x
  have hdecomp := omRecoverEndoCc_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie
  rw [hdecomp, iteratedCovGrad_add]
  rw [show ((iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀) +
        iteratedCovGrad (I := I) g₀ 1 1 i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) =
      (iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x +
        (iteratedCovGrad (I := I) g₀ 1 1 i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + i) x _ _) ?_
  have hraise : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 1 i
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) ≤ R ^ 2 := by
    have hiso := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M)
      g₀ 0
      (ccTensor02Symm (I := I) (M := M) g₀ T) i x
    rw [hiso]
    exact (riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le g₀ T i x).trans (hTjet i (by omega) x)
  have hid : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 := by
    match i, hi with
    | 0, _ =>
        rw [iteratedCovGrad_zero]
        exact riemannianFiberNormSq_idEndo_le (I := I) (M := M) g₀ x
    | (m + 1), _ =>
        have hzero : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
            ((iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
              (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) = 0 := by
          rw [← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 1 1 m
            (sharpFlatEndoCc (I := I) g₀ g₀) x]
          rw [covGrad_sharpFlatEndoCc_self_eq_zero, iteratedCovGrad_zero_tensor]
          rw [show ((0 : SmoothCcTensor g₀ 1 (1 + 1 + m)).toSection x) =
              (0 : TensorRSSpace 1 (1 + 1 + m) I x) from by
            rw [SmoothCcTensor.toSection_zero]; rfl]
          exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ 1 (1 + 1 + m) x
        rw [hzero]
        positivity
  have hidnn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + i) x _
  have hraisenn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 1 i
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + i) x _
  linarith [hid, hraise]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
