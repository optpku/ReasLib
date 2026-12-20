/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.OrderZero.Identities


open DifferentialGeometry.TensorMetric (coframeS coframeS_apply riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (covGrad)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (g0FlatCLM cotangentToDual_g0FlatCLM)
open DifferentialGeometry.Geometry.Curvature
  (abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_g1_inner_le_two_sqrt (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δs : ℝ} (hδs1 : δs ≤ 1)
    (hb : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δs)
    (x : M) (u w : TangentSpace I x) :
    |g₁.inner x u w| ≤
      2 * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w)) := by
  rw [htie x u w]
  refine le_trans (abs_add_le _ _) ?_
  have h1 := abs_metric_inner_le (I := I) (M := M) g₀ x u w
  have h2 := hb x u w
  have hnn : 0 ≤ Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2' : |ccTensorBilinSymm (I := I) g₀ P x u w| ≤
      Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w) :=
    h2.trans (by
      calc
        δs * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w) =
            δs * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w)) := by ring
        _ ≤ 1 * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w)) :=
          mul_le_mul_of_nonneg_right hδs1 hnn
        _ = Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w) := one_mul _)
  linarith only [h1, h2']

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem toModel_coframeS_two (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 2 → Fin n)
    (p q : TangentSpace I x) :
    Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K) ![(p : E), (q : E)] =
      g₀.inner x (e (K 0)) p * g₀.inner x (e (K 1)) q := by
  rw [show Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K) ![(p : E), (q : E)] =
      coframeS (I := I) (M := M) g₀ x 2 e K ![p, q] from rfl]
  rw [coframeS_apply (I := I) (M := M) g₀ x 2 e K ![p, q], Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem exists_fixed_connectionDifference_sqrt_bound (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v w : TangentSpace I x),
      Real.sqrt (g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x v w)
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x v w)) ≤
        C * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 1 2 (connectionDifferenceSection (I := I) g_bg g₀)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro x v w
  set cd : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x v w with hcd_def
  set W : TensorRSSpace 1 2 I x := connectionDifferenceFib (I := I) g_bg g₀ x with hW_def
  have hval : W (g0FlatCLM (I := I) g₀ x cd) ![v, w] = g₀.inner x cd cd := by
    change ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g_bg g₀ x)
      (g0FlatCLM (I := I) g₀ x cd)) ![v, w] = g₀.inner x cd cd
    rw [connectionDifferenceFib_apply_eval (I := I) g_bg g₀ x (g0FlatCLM (I := I) g₀ x cd) ![v, w]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (g0FlatCLM (I := I) g₀ x cd)
          (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x v w) =
        cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x cd)
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x v w) from
      (cotangentToDual_apply (I := I) (x := x) _ _).symm]
    rw [cotangentToDual_g0FlatCLM (I := I) g₀ x cd]
  have habs := TensorMetric.abs_flat_eval_le_sqrt_riemannianFiberNormSq g₀ x W cd ![v, w]
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc] at habs
  rw [hval] at habs
  have hcdcd_nn : 0 ≤ g₀.inner x cd cd := metric_inner_self_nonneg (I := I) (M := M) g₀ x cd
  rw [abs_of_nonneg hcdcd_nn] at habs
  have hWnorm : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W) ≤
      Real.sqrt K := by
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W ≤ K := by
      have h := hK x
      rw [connectionDifferenceSection_toSection] at h
      rw [hW_def]
      exact h
    exact Real.sqrt_le_sqrt h2
  set NA : ℝ := Real.sqrt (g₀.inner x cd cd) with hNA_def
  have hNA_nn : 0 ≤ NA := Real.sqrt_nonneg _
  have hAA_sq : g₀.inner x cd cd = NA ^ 2 := by rw [hNA_def, Real.sq_sqrt hcdcd_nn]
  set Sv : ℝ := Real.sqrt (g₀.inner x v v) with hSv_def
  set Sw : ℝ := Real.sqrt (g₀.inner x w w) with hSw_def
  have hSv_nn : 0 ≤ Sv := Real.sqrt_nonneg _
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  set NW : ℝ := Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W) with hNW_def
  have hNW_nn : 0 ≤ NW := Real.sqrt_nonneg _
  have hprim' : NA ^ 2 ≤ NW * NA * Sv * Sw := by
    rw [← hAA_sq]
    exact habs
  have hNA_le : NA ≤ NW * Sv * Sw := by
    rcases eq_or_lt_of_le hNA_nn with hNA0 | hNApos
    · rw [← hNA0]
      positivity
    · have hkey : NA * NA ≤ NA * (NW * Sv * Sw) := by
        rw [show NA * NA = NA ^ 2 from by ring]
        refine le_trans hprim' ?_
        apply le_of_eq; ring
      exact le_of_mul_le_mul_left hkey hNApos
  calc NA ≤ NW * Sv * Sw := hNA_le
    _ ≤ Real.sqrt K * Sv * Sw := by
        have hprod_nn : 0 ≤ Sv * Sw := mul_nonneg hSv_nn hSw_nn
        nlinarith only [hWnorm, hprod_nn, hSv_nn, hSw_nn, hNW_nn]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem covGrad_connectionDifferenceSection_flat_eval_eq_inner_local
    (g₀ g_c : SmoothRiemannianMetric I M) (x : M) (v w u : TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g_c g₀)).toSection x)
          (g0FlatCLM (I := I) g₀ x
            (covDerivConnectionDifference (I := I) g₀ g_c
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w)
              (smoothExtensionTangent (I := I) x u) x)))
        (Fin.cons v (Fin.cons u ![w])) =
      g₀.inner x
        (covDerivConnectionDifference (I := I) g₀ g_c
          (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x w)
          (smoothExtensionTangent (I := I) x u) x)
        (covDerivConnectionDifference (I := I) g₀ g_c
          (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x w)
          (smoothExtensionTangent (I := I) x u) x) := by
  classical
  set A : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g_c
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent (I := I) x u) x with hA_def
  set Xsec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent_contMDiff (I := I) x v) with hXsec_def
  set Ysec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x u)
      (smoothExtensionTangent_contMDiff (I := I) x u) with hYsec_def
  set Zsec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent_contMDiff (I := I) x w) with hZsec_def
  have hXx : Xsec x = v := smoothExtensionTangent_eq (I := I) x v
  have hYx : Ysec x = u := smoothExtensionTangent_eq (I := I) x u
  have hZx : Zsec x = w := smoothExtensionTangent_eq (I := I) x w
  have hA_bridge : covDerivConnectionDifference (I := I) g₀ g_c Xsec Zsec Ysec x = A := by
    rw [hA_def]; rfl
  obtain ⟨om, hom⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y) x
    (g0FlatCLM (I := I) g₀ x A)
  have hbridge := connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) g_c g₀ om Xsec Ysec Zsec x
  rw [hom, hXx, hYx, hZx, hA_bridge] at hbridge
  have hflatA : (g0FlatCLM (I := I) g₀ x A) (fun _ : Fin 1 => A) = g₀.inner x A A := by
    rw [show (g0FlatCLM (I := I) g₀ x A) (fun _ : Fin 1 => A) =
        cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x A) A from
      (cotangentToDual_apply (I := I) (x := x) _ _).symm]
    rw [cotangentToDual_g0FlatCLM (I := I) g₀ x A A]
  rw [hflatA] at hbridge
  rw [hA_def]
  exact hbridge

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
set_option backward.isDefEq.respectTransparency true in
theorem exists_fixed_covDerivConnectionDifference_sqrt_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v w u : TangentSpace I x),
      Real.sqrt (g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ g_bg
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) g₀ g_bg
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)) ≤
        C * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 1 3 (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g_bg g₀))
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro x v w u
  let instW : Bundle.RiemannianBundle (fun y : M => Tensor0SBundle.TensorRSSpace 1 3 I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 1 3
  set W : Tensor0SBundle.TensorRSSpace 1 3 I x :=
    (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g_bg g₀)).toSection x
    with hW_def
  set A : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g_bg
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent (I := I) x u) x with hA_def
  have hAA_nn : 0 ≤ g₀.inner x A A := metric_inner_self_nonneg (I := I) (M := M) g₀ x A
  set NA : ℝ := Real.sqrt (g₀.inner x A A) with hNA_def
  have hNA_nn : 0 ≤ NA := Real.sqrt_nonneg _
  have hbridge := covGrad_connectionDifferenceSection_flat_eval_eq_inner_local (I := I) (M := M)
    g₀ g_bg x v w u
  rw [← hA_def, ← hW_def] at hbridge
  have hprim := abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt (I := I) (M := M) g₀ x W A v u
    w
  rw [hbridge] at hprim
  rw [abs_of_nonneg hAA_nn] at hprim
  have hAA_sq : g₀.inner x A A = NA ^ 2 := by rw [hNA_def, Real.sq_sqrt hAA_nn]
  set Sv : ℝ := Real.sqrt (g₀.inner x v v) with hSv_def
  set Sw : ℝ := Real.sqrt (g₀.inner x w w) with hSw_def
  set Su : ℝ := Real.sqrt (g₀.inner x u u) with hSu_def
  have hSv_nn : 0 ≤ Sv := Real.sqrt_nonneg _
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  have hSu_nn : 0 ≤ Su := Real.sqrt_nonneg _
  set NW : ℝ := ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ with hNW_def
  have hNW_nn : 0 ≤ NW := norm_nonneg _
  have hWnorm : NW ≤ Real.sqrt K := by
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W ≤ K := hK x
    have h1 : NW ^ 2 ≤ K := by
      rw [hNW_def, ← riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 1 3 x W]
      exact h2
    calc NW = Real.sqrt (NW ^ 2) := (Real.sqrt_sq hNW_nn).symm
      _ ≤ Real.sqrt K := Real.sqrt_le_sqrt h1
  have hprim' : NA ^ 2 ≤ NW * NA * Sv * Su * Sw := by
    rw [← hAA_sq]
    exact hprim
  have hNA_le : NA ≤ NW * Sv * Sw * Su := by
    rcases eq_or_lt_of_le hNA_nn with hNA0 | hNApos
    · rw [← hNA0]
      positivity
    · have hkey : NA * NA ≤ NA * (NW * Sv * Su * Sw) := by
        rw [show NA * NA = NA ^ 2 from by ring]
        refine le_trans hprim' ?_
        apply le_of_eq; ring
      have hcancel := le_of_mul_le_mul_left hkey hNApos
      calc NA ≤ NW * Sv * Su * Sw := hcancel
        _ = NW * Sv * Sw * Su := by ring
  calc NA ≤ NW * Sv * Sw * Su := hNA_le
    _ ≤ Real.sqrt K * Sv * Sw * Su := by
        have hprod_nn : 0 ≤ Sv * Sw * Su := by positivity
        nlinarith only [hWnorm, hprod_nn, hSv_nn, hSw_nn, hSu_nn, hNW_nn]

end DifferentialGeometry.Analysis.Sobolev

end
