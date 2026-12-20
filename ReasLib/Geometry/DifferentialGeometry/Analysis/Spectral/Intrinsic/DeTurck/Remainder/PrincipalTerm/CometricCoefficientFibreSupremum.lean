/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.SpectralGarding
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.ConnectionLaplacian.CommutatorCoefficientTame
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.ChartSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.AffinePointwiseNormIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiniteProductHolder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ResolventFactorization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedMixedTensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply fiberNormSqComponent fiberNormSqComponent_add fiberNormSqComponent_smul
    riemannianFiberNormSq riemannianFiberNormSq_eq_sum_componentRS_sq
    riemannianFiberNormSq_eq_tensorInnerPointwise tensorInnerPointwise_nonneg
    tensorPointwiseNorm)

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le
    (g₀ ga gb : SmoothRiemannianMetric I M)
    (ha hb : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie_a : ∀ (y : M) (v w : TangentSpace I y),
      ga.inner y v w = g₀.inner y v w + ha y v w)
    (htie_b : ∀ (y : M) (v w : TangentSpace I y),
      gb.inner y v w = g₀.inner y v w + hb y v w)
    {δa δb δab : ℝ} (hδa_lt : δa < 1)
    (hδa : metricCauchySchwarzBound (I := I) (M := M) g₀ ha δa)
    (hδb_lt : δb < 1) (hδb_nn : 0 ≤ δb)
    (hδb : metricCauchySchwarzBound (I := I) (M := M) g₀ hb δb)
    (hδab_nn : 0 ≤ δab)
    (hδab : metricCauchySchwarzBound (I := I) (M := M) g₀ (fun y => ha y - hb y) δab)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga
          - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δab / ((1 - δa) * (1 - δb))) ^ 2 := by
  apply riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le_of_unit
  intro v hv
  have hsqrt :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.sqrt_inner_metricComparisonDifferenceEndomorphism_sub_le
      g₀ ga gb ha hb htie_a htie_b hδa_lt hδa hδb_lt hδb_nn hδb hδab_nn hδab x v
  rw [hv, Real.sqrt_one, mul_one] at hsqrt
  exact (Real.sqrt_le_iff.mp hsqrt).2

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma metricPrincipalDefect_metricPerturbationPath_eq_lie_sub_lichnerowicz
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) :
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) =
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.deTurckLieSecondOrderPrincipalCoeff
          (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s
            + linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s) := by
  rw [deTurckMetricPrincipalDefectTotal, linearizedRicciSecondOrderFieldLichnerowicz]
  set X : SmoothCcTensor g₀ 4 2 :=
    ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hX
  set Y : SmoothCcTensor g₀ 4 2 :=
    traceHessianCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hY
  have hhalf : (1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Y = Y := by
    rw [← add_smul]
    norm_num
  have hgrp : (X - (1 / 2 : ℝ) • Y) + (X - (1 / 2 : ℝ) • Y) =
      (X + X) - ((1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Y) := by abel
  rw [hgrp, hhalf]
  abel

set_option backward.isDefEq.respectTransparency false in
private lemma metricPerturbationPath_ratio_le (t δ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1) :
    t * δ / (1 - t * δ) ≤ t * (δ / (1 - δ)) := by
  have h1δ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ_lt
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  calc
    t * δ / (1 - t * δ) ≤ t * δ / (1 - δ) :=
      div_le_div_of_nonneg_left (mul_nonneg ht0 hδ0) h1δ (sub_le_sub_left htδ_le 1)
    _ = t * (δ / (1 - δ)) := by ring

set_option backward.isDefEq.respectTransparency false in
private lemma metricPerturbationPath_cometric_difference_ratio_le (t δ : ℝ)
    (ht1 : t ≤ 1) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) :
    (1 - t) * δ / ((1 - t * δ) * (1 - δ)) ≤
      (3 / 2) * ((1 - t) * (δ / (1 - δ))) := by
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have h1δ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ_lt
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  have h1tδ : (0 : ℝ) < 1 - t * δ := sub_pos.mpr (lt_of_le_of_lt htδ_le hδ_lt)
  have hden : (2 / 3 : ℝ) ≤ 1 - t * δ := by
    linarith [le_trans htδ_le hδ_le]
  have hinv : 1 / (1 - t * δ) ≤ (3 / 2 : ℝ) := by
    rw [div_le_iff₀ h1tδ]
    calc
      (1 : ℝ) = (3 / 2) * (2 / 3) := by norm_num
      _ ≤ (3 / 2) * (1 - t * δ) :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
  have hA : 0 ≤ (1 - t) * (δ / (1 - δ)) :=
    mul_nonneg (sub_nonneg.mpr ht1) (div_nonneg hδ0 (le_of_lt h1δ))
  calc
    (1 - t) * δ / ((1 - t * δ) * (1 - δ)) =
        ((1 - t) * (δ / (1 - δ))) * (1 / (1 - t * δ)) := by
          field_simp
    _ ≤ ((1 - t) * (δ / (1 - δ))) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hinv hA
    _ = (3 / 2) * ((1 - t) * (δ / (1 - δ))) := by ring

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckPhiTotPath_integrand_fibreSupremum_le
    (g₀ : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1)
    (h1δ : (0 : ℝ) < 1 - δ)
    (hδT : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T₀) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g₁ : SmoothRiemannianMetric I M)
    (hg₁_def : g₁ = tensorSectionRealizeMetric (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT)
    (C1 Δ1 : SmoothCcTensor g₀ 4 2)
    (hC1_def : C1 = deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
    (hΔ1_def : Δ1 = deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (Φ : ℝ → SmoothCcTensor g₀ 4 2)
    (hΦ_def : Φ = fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ s))
    (x : M) (Cx : Tensor0SBundle.TensorRSModel 4 2 ℝ E)
    (hCx_def : Cx = Tensor0SBundle.TensorRSSpace.toModel (C1.toSection x)
      + Tensor0SBundle.TensorRSSpace.toModel (Δ1.toSection x))
    (fC κ : ℝ) (hfC_nn : 0 ≤ fC)
    (hκ_def : κ = δ / (1 - δ))
    (hsqrt_n3 : ∀ r : ℝ, 0 ≤ r →
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2) = fC * r)
    (hIccS : Set.Icc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx) ≤
        fC * κ * (4 * t + (3 / 2) * (1 - t)) := by
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  set g_t : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ t with hg_t_def
  set Δt : SmoothCcTensor g₀ 4 2 :=
    deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g_t with hΔt_def
  clear_value Δt
  have htδ_nn : (0 : ℝ) ≤ t * δ := mul_nonneg ht0 hδ0
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  have htδ_lt : t * δ < 1 := lt_of_le_of_lt htδ_le hδ_lt
  have h1tδ : (0 : ℝ) < 1 - t * δ := sub_pos.mpr htδ_lt
  have htie_t : ∀ (y : M) (v w : TangentSpace I y),
      g_t.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2)
      hδT hδZ (hIccS ht) y v w
  clear_value g_t
  have hcp : convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t
      = t • T₀ := by
    rw [show convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t =
        (1 - t) • (0 : SmoothCcTensor g₀ 0 2) + t • T₀ from rfl, smul_zero, zero_add]
  have hbilin_cp : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w =
        t * ccTensorBilinSymm (I := I) g₀ T₀ y v w := by
    intro y v w
    rw [hcp, ccTensorBilinSymm_smul]
  have hδa : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t)) (t * δ) := by
    intro y v w
    rw [hbilin_cp y v w, abs_mul, abs_of_nonneg ht0]
    have hbase := hδT y v w
    have hs1 : (0 : ℝ) ≤ Real.sqrt (g₀.inner y v v) := Real.sqrt_nonneg _
    have hs2 : (0 : ℝ) ≤ Real.sqrt (g₀.inner y w w) := Real.sqrt_nonneg _
    calc t * |ccTensorBilinSymm (I := I) g₀ T₀ y v w|
        ≤ t * (δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w)) :=
          mul_le_mul_of_nonneg_left hbase ht0
      _ = t * δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by ring
  have hδab : metricCauchySchwarzBound (I := I) (M := M) g₀
      (fun y => ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y
        - ccTensorBilinSymm (I := I) g₀ T₀ y) ((1 - t) * δ) := by
    intro y v w
    beta_reduce
    have hval : (ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y
        - ccTensorBilinSymm (I := I) g₀ T₀ y) v w =
        ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w
          - ccTensorBilinSymm (I := I) g₀ T₀ y v w := rfl
    rw [hval, hbilin_cp y v w]
    have hfact : t * (ccTensorBilinSymm (I := I) g₀ T₀ y v w)
        - ccTensorBilinSymm (I := I) g₀ T₀ y v w =
        (t - 1) * (ccTensorBilinSymm (I := I) g₀ T₀ y v w) := by ring
    rw [hfact, abs_mul, abs_of_nonpos (sub_nonpos.mpr ht1)]
    have hbase := hδT y v w
    have habs_nn : (0 : ℝ) ≤ |ccTensorBilinSymm (I := I) g₀ T₀ y v w| := abs_nonneg _
    calc -(t - 1) * |ccTensorBilinSymm (I := I) g₀ T₀ y v w|
        = (1 - t) * |ccTensorBilinSymm (I := I) g₀ T₀ y v w| := by ring
      _ ≤ (1 - t) * (δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w)) :=
          mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1)
      _ = (1 - t) * δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by ring
  have htie_1 : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T₀ y v w := by
    intro y v w
    rw [hg₁_def]
    exact tensorSectionRealizeMetric_inner (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT y v w
  have hΔt_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (t * δ / (1 - t * δ)) ^ 2 := by
    rw [hΔt_def]
    exact riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le (I := I) (M := M)
      g₀ g_t _ htie_t htδ_lt htδ_nn hδa x
  have hΔt_sqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      (Δt.toSection x)) ≤ fC * (t * δ / (1 - t * δ)) := by
    refine le_trans (Real.sqrt_le_sqrt hΔt_riemannianFiberNormSq) ?_
    rw [hsqrt_n3 _ (div_nonneg htδ_nn (le_of_lt h1tδ))]
  have hdev_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      ((Δt - Δ1).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) ^ 2 := by
    rw [hΔt_def, hΔ1_def]
    exact riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le (I := I) (M := M) g₀ g_t g₁ _ _
      htie_t htie_1 htδ_lt hδa hδ_lt hδ0 hδT
      (mul_nonneg (sub_nonneg.mpr ht1) hδ0) hδab x
  have hdev_sqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      ((Δt - Δ1).toSection x)) ≤
      fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := by
    refine le_trans (Real.sqrt_le_sqrt hdev_riemannianFiberNormSq) ?_
    rw [hsqrt_n3 _ (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hδ0)
      (le_of_lt (mul_pos h1tδ h1δ)))]
  have hdecomp : Φ t - C1 - Δ1 = principalSymbolCorrection g₀ Δt + (Δt - Δ1) := by
    rw [hΦ_def, hC1_def, hΔt_def]
    dsimp only
    rw [← hg_t_def,
      deTurckMetricPrincipalDefectTotal_eq_correction_add_trace,
      deTurckMetricPrincipalDefectTotal_eq_correction_add_trace,
      deTurckPrincipalCometricCoeff, principalSymbolCorrection_sub]
    abel
  have hΨmodel : Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx =
      Tensor0SBundle.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x) := by
    rw [show ((Φ t - C1 - Δ1).toSection x : Tensor0SBundle.TensorRSSpace 4 2 I x) =
        (Φ t - C1).toSection x - Δ1.toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rw [show ((Φ t - C1).toSection x : Tensor0SBundle.TensorRSSpace 4 2 I x) =
        (Φ t).toSection x - C1.toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rw [Tensor0SBundle.TensorRSSpace.toModel_sub,
      Tensor0SBundle.TensorRSSpace.toModel_sub, hCx_def]
    abel
  have htri : tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
      (Tensor0SBundle.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x)) ≤
      4 * (fC * (t * δ / (1 - t * δ)))
        + fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := by
    rw [hdecomp, show ∀ W : SmoothCcTensor g₀ 4 2,
      tensorPointwiseNorm g₀ 4 2 x (Tensor0SBundle.TensorRSSpace.toModel (W.toSection x)) =
        Real.sqrt (riemannianFiberNormSq g₀ 4 2 x (W.toSection x)) by
      intro W
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
      rfl]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
    refine (DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le
      g₀ 4 2 x _ _).trans (add_le_add ?_ hdev_sqrt)
    exact (sqrt_fiberNormSq_principalSymbolCorrection_le g₀ Δt 0 x).trans
      (mul_le_mul_of_nonneg_left hΔt_sqrt (by norm_num))
  have hrate1 : t * δ / (1 - t * δ) ≤ t * κ := by
    rw [hκ_def]
    exact metricPerturbationPath_ratio_le t δ ht0 ht1 hδ0 hδ_lt
  have hrate2 : (1 - t) * δ / ((1 - t * δ) * (1 - δ)) ≤ (3 / 2) * ((1 - t) * κ) := by
    rw [hκ_def]
    exact metricPerturbationPath_cometric_difference_ratio_le t δ ht1 hδ0 hδ_le
  calc tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
        (Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)
      = tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
        (Tensor0SBundle.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x)) := by
        rw [hΨmodel]
    _ ≤ 4 * (fC * (t * δ / (1 - t * δ)))
        + fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := htri
    _ ≤ 4 * (fC * (t * κ)) + fC * ((3 / 2) * ((1 - t) * κ)) := by
        have e1 : fC * (t * δ / (1 - t * δ)) ≤ fC * (t * κ) :=
          mul_le_mul_of_nonneg_left hrate1 hfC_nn
        have e2 : fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) ≤
            fC * ((3 / 2) * ((1 - t) * κ)) :=
          mul_le_mul_of_nonneg_left hrate2 hfC_nn
        exact add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num)) e2
    _ = fC * κ * (4 * t + (3 / 2) * (1 - t)) := by ring

set_option backward.isDefEq.respectTransparency false in
theorem exists_deTurckPhiTotPathIntegral_sub_background_sub_principalCometricCoeff_fibreSup_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3)
    (hδ_fibre : ∀ (T₀ : SmoothCcTensor g₀ 0 2),
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ ≤ R₀ →
      metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T₀) δ) :
    ∃ εCD : ℝ, 0 ≤ εCD ∧
      (0 ≤ δ → εCD ≤ 3 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T₀ x v w = smoothCcTensorBilinForm (I := I) g₀ T₀ x w
            v) →
        ∀ (hball : ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ ≤ R₀),
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
            ((DeTurckCoefficients.rhsTopPathIntegral (I := I) (M := M) g₀ T₀
                  (0 : SmoothCcTensor g₀ 0 2)
                  (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball)
                  (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                  (hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
                    (by
                      rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
                          from (zero_smul _ _).symm, ccTensorToHs_smul,
                        norm_smul, Real.norm_eq_abs]
                      simpa using hR₀)) -
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ -
                deTurckPrincipalCometricCoeff (I := I) (M := M) g₀
                  (tensorSectionRealizeMetric (I := I) g₀ T₀
                    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                    (hδ_fibre T₀ hball))).toSection x) ≤ εCD ^ 2 := by
  classical
  have hfC_nn : (0 : ℝ) ≤ deTurckTermFibreConst (Module.finrank ℝ E) :=
    de_turck_term_fibre_const_nonneg _
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, le_refl 0, fun hδ0' => ?_, fun T₀ hTsymm hball x => (hM.false x).elim⟩
    have hκ_nn : (0 : ℝ) ≤ δ / (1 - δ) := div_nonneg hδ0' (le_of_lt h1δ)
    positivity
  · have hδ0 : 0 ≤ δ :=
      delta_nonneg_of_ball_gFibreOpBound (I := I) (M := M) g₀ a hR₀ hδ_fibre
    have hκ_nn : (0 : ℝ) ≤ δ / (1 - δ) := div_nonneg hδ0 (le_of_lt h1δ)
    refine ⟨(11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)),
      mul_nonneg (mul_nonneg (by norm_num) hfC_nn) hκ_nn,
      fun _ => by
        calc
          (11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) =
              (11 / 4 : ℝ) * (deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) := by ring
          _ ≤ 3 * (deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hfC_nn hκ_nn)
          _ = 3 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) := by ring,
      ?_⟩
    intro T₀ hTsymm hball x
    set fC : ℝ := deTurckTermFibreConst (Module.finrank ℝ E) with hfC_def
    have hfC_sqrt : fC = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) := rfl
    set κ : ℝ := δ / (1 - δ) with hκ_def
    have hδT := hδ_fibre T₀ hball
    have hδZ := hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
      (by
        rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
            from (zero_smul _ _).symm, ccTensorToHs_smul, norm_smul, Real.norm_eq_abs]
        simpa using hR₀)
    set g₁ : SmoothRiemannianMetric I M := tensorSectionRealizeMetric (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball) with hg₁_def
    set P : SmoothCcTensor g₀ 4 2 := DeTurckCoefficients.rhsTopPathIntegral (I := I) (M := M) g₀ T₀
      (0 : SmoothCcTensor g₀ 0 2)
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball)
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
      (hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
        (by
          rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
              from (zero_smul _ _).symm, ccTensorToHs_smul, norm_smul, Real.norm_eq_abs]
          simpa using hR₀)) with hP_def
    set C1 : SmoothCcTensor g₀ 4 2 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
      with hC1_def
    set Δ1 : SmoothCcTensor g₀ 4 2 := deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁
      with hΔ1_def
    set Φ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ s) with hΦ_def
    have hjoint : JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ) Φ :=
      DeTurckCoefficients.rhs_top_path_joint (I := I) (M := M) g₀ T₀
        (0 : SmoothCcTensor g₀ 0 2) hδT hδZ
    have hSIu : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
    have hIccS : Set.Icc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
    have hjointC : JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ) Φ := by
      have h := hjoint
      rw [JointlySmoothCcTensorFamily] at h
      exact h
    have hslice : ContinuousOn (fun t : ℝ =>
        Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x))
        (metricPerturbationPathDomain δ δ) :=
      DifferentialGeometry.jointContMDiff_toModel_continuous_slice
        (I := I) g₀ 4 2 Φ (metricPerturbationPathDomain δ δ) hjointC x
    have hcontIcc : ContinuousOn (fun t : ℝ =>
        Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x)) (Set.Icc (0 : ℝ) 1) :=
      hslice.mono hIccS
    set Cx : Tensor0SBundle.TensorRSModel 4 2 ℝ E :=
      Tensor0SBundle.TensorRSSpace.toModel (C1.toSection x)
        + Tensor0SBundle.TensorRSSpace.toModel (Δ1.toSection x) with hCx_def
    have hsecPD : ((P - C1 - Δ1).toSection x : Tensor0SBundle.TensorRSSpace 4 2 I x) =
        P.toSection x - C1.toSection x - Δ1.toSection x := by
      rw [show ((P - C1 - Δ1).toSection x : Tensor0SBundle.TensorRSSpace 4 2 I x) =
          (P - C1).toSection x - Δ1.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [show ((P - C1).toSection x : Tensor0SBundle.TensorRSSpace 4 2 I x) =
          P.toSection x - C1.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
    have hint_fPhi : IntervalIntegrable (fun t : ℝ =>
        Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x))
        MeasureTheory.volume 0 1 :=
      (hslice.mono hSIu).intervalIntegrable
    have hDmodel : Tensor0SBundle.TensorRSSpace.toModel ((P - C1 - Δ1).toSection x) =
        ∫ t in (0 : ℝ)..1,
          (Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx) := by
      rw [hsecPD, Tensor0SBundle.TensorRSSpace.toModel_sub,
        Tensor0SBundle.TensorRSSpace.toModel_sub]
      rw [show Tensor0SBundle.TensorRSSpace.toModel (P.toSection x) =
          ∫ t in (0 : ℝ)..1, Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) from by
        rw [hP_def]
        unfold DeTurckCoefficients.rhsTopPathIntegral
        rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pathIntegralCoeffField_toModel]]
      rw [intervalIntegral.integral_sub hint_fPhi intervalIntegrable_const,
        intervalIntegral.integral_const, hCx_def]
      norm_num
      abel
    clear_value P C1 Δ1 g₁ Φ Cx
    have hsqrt_n3 : ∀ r : ℝ, 0 ≤ r →
        Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2) = fC * r := by
      intro r hr
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr, hfC_sqrt]
    have hsup :=
      deTurckPhiTotPath_integrand_fibreSupremum_le (I := I) (M := M) g₀ T₀
        hδ_le hδ0 hδ_lt h1δ hδT hδZ g₁ hg₁_def C1 Δ1 hC1_def hΔ1_def
        Φ hΦ_def x Cx hCx_def fC κ hfC_nn hκ_def hsqrt_n3 hIccS
    have hriemannianFiberNormSq_tpn : riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
        ((P - C1 - Δ1).toSection x) =
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (Tensor0SBundle.TensorRSSpace.toModel ((P - C1 - Δ1).toSection x)) ^ 2 := by
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
      unfold tensorPointwiseNorm
      rw [Real.sq_sqrt (tensorInnerPointwise_nonneg (I := I) (M := M) g₀ 4 2 x _)]
    rw [hriemannianFiberNormSq_tpn, hDmodel]
    calc
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (∫ t in (0 : ℝ)..1,
            (Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)) ^ 2
        ≤ ((fC * κ) * (((4 : ℝ) + 3 / 2) / 2)) ^ 2 :=
          tensorPointwiseNorm_intervalIntegral_sq_le_of_affine_bound
            (I := I) (M := M) g₀ 4 2 x
            (fun t => Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)
            (fC * κ) 4 (3 / 2) (hcontIcc.sub continuousOn_const) hsup
      _ = ((11 / 4 : ℝ) * fC * κ) ^ 2 := by ring
      _ = ((11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) *
            (δ / (1 - δ))) ^ 2 := by rw [hfC_def, hκ_def]

end

end Spectral
end Analysis
end DifferentialGeometry

end
