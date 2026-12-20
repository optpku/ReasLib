/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Retag
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Metric
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem fibreNormSq_cross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) (x : M) (T : SmoothCcTensor g₀ 0 s) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      Λ ^ s * riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
        ((SmoothCcTensor.retagEquiv _ gBase _ _ T).toSection x) := by
  rw [TensorMetric.riemannianFiberNormSq_eq_normSq0S_unit,
    TensorMetric.riemannianFiberNormSq_eq_normSq0S_unit]
  have h := (normSq0S_le_of_metric_equiv (I := I) gBase g₀ x s hΛ (hequiv x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T.toSection x)
      (unitZeroSec (I := I) (M := M) x))).2
  rwa [zpow_natCast] at h

def morreyUniformConst (Λ Cb Kjet : ℝ) (n s : ℕ) : ℝ :=
  Real.sqrt (Λ ^ s) * (Cb * ((n / 2 + 2 : ℕ) : ℝ) * Kjet)

lemma morreyUniformConst_nonneg {Λ Cb Kjet : ℝ} (hΛ : 0 ≤ Λ) (hCb : 0 ≤ Cb)
    (hKjet : 0 ≤ Kjet) (n s : ℕ) : 0 ≤ morreyUniformConst Λ Cb Kjet n s := by
  unfold morreyUniformConst
  have hp : (0 : ℝ) ≤ Λ ^ s := pow_nonneg hΛ s
  positivity

lemma morreyUniformConst_sq {Λ Cb Kjet : ℝ} (hΛ : 0 ≤ Λ) (n s : ℕ) :
    morreyUniformConst Λ Cb Kjet n s ^ 2 =
      Λ ^ s * (Cb ^ 2 * (((n / 2 + 2 : ℕ) : ℝ) ^ 2 * Kjet ^ 2)) := by
  unfold morreyUniformConst
  rw [mul_pow, Real.sq_sqrt (pow_nonneg hΛ s)]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
theorem fibreMorrey_uniform
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) {Cb Kjet : ℝ}
    (hbase : ∀ (W : SmoothCcTensor gBase 0 s) (y : M),
      riemannianFiberNormSq (I := I) (M := M) gBase 0 s y (W.toSection y) ≤
        Cb ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) gBase 0 s j W‖ ^ 2)
    (hjet : ∀ (S : SmoothCcTensor g₀ 0 s),
      ∀ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
        ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ S)‖ ≤
          Kjet * ∑ i ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s i S‖)
    (T : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      morreyUniformConst Λ Cb Kjet (Module.finrank ℝ E) s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s j T‖ ^ 2 := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  set Q : ℝ := ∑ i ∈ Finset.range w, ‖iteratedCovGrad (I := I) g₀ 0 s i T‖ ^ 2
    with hQ_def
  set S : ℝ := ∑ i ∈ Finset.range w, ‖iteratedCovGrad (I := I) g₀ 0 s i T‖
    with hS_def
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hCS : S ^ 2 ≤ (w : ℝ) * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range w)
      (f := fun i => ‖iteratedCovGrad (I := I) g₀ 0 s i T‖)
    simpa [hS_def, hQ_def] using h
  have hjet_sq : ∀ j ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ T)‖ ^ 2 ≤
        Kjet ^ 2 * S ^ 2 := by
    intro j hj
    have h := hjet T j hj
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ T)‖ ^ 2
        ≤ (Kjet * S) ^ 2 := h2
      _ = Kjet ^ 2 * S ^ 2 := by ring
  have hjet_sum : (∑ j ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ T)‖ ^ 2) ≤
      (w : ℝ) ^ 2 * Kjet ^ 2 * Q := by
    have hstep := Finset.sum_le_sum hjet_sq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep
    have hmul : (w : ℝ) * (Kjet ^ 2 * S ^ 2) ≤
        (w : ℝ) * (Kjet ^ 2 * ((w : ℝ) * Q)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg w)
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg Kjet)
    calc (∑ j ∈ Finset.range w,
        ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ T)‖ ^ 2)
        ≤ (w : ℝ) * (Kjet ^ 2 * S ^ 2) := hstep
      _ ≤ (w : ℝ) * (Kjet ^ 2 * ((w : ℝ) * Q)) := hmul
      _ = (w : ℝ) ^ 2 * Kjet ^ 2 * Q := by ring
  have hCb_sq_nn : (0 : ℝ) ≤ Cb ^ 2 := sq_nonneg Cb
  have hbase' :
      riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
          ((SmoothCcTensor.retagEquiv _ gBase _ _ T).toSection x) ≤
        Cb ^ 2 * ((w : ℝ) ^ 2 * Kjet ^ 2 * Q) :=
    le_trans (hbase (SmoothCcTensor.retagEquiv _ gBase _ _ T) x)
      (mul_le_mul_of_nonneg_left hjet_sum hCb_sq_nn)
  have hfib := fibreNormSq_cross_le (I := I) gBase g₀ hΛ hequiv s x T
  have hpow_nn : (0 : ℝ) ≤ Λ ^ s := pow_nonneg hΛ0 s
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x)
      ≤ Λ ^ s * riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
          ((SmoothCcTensor.retagEquiv _ gBase _ _ T).toSection x) := hfib
    _ ≤ Λ ^ s * (Cb ^ 2 * ((w : ℝ) ^ 2 * Kjet ^ 2 * Q)) :=
        mul_le_mul_of_nonneg_left hbase' hpow_nn
    _ = morreyUniformConst Λ Cb Kjet (Module.finrank ℝ E) s ^ 2 * Q := by
        rw [morreyUniformConst_sq hΛ0, ← hw_def]
        ring

def baseMorreyConst (gBase : SmoothRiemannianMetric I M) (r s : ℕ) : ℝ :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose

omit [BoundarylessManifold I M] in
lemma baseMorreyConst_nonneg (gBase : SmoothRiemannianMetric I M) (r s : ℕ) :
    0 ≤ baseMorreyConst (I := I) (M := M) gBase r s :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose_spec.1

omit [BoundarylessManifold I M] in
lemma fibreNormSq_le_baseMorreyConst
    (gBase : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor gBase r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) gBase r s x (W.toSection x) ≤
      baseMorreyConst (I := I) (M := M) gBase r s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) gBase r s j W‖ ^ 2 :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose_spec.2 W x

omit [BoundarylessManifold I M] in
theorem fibreMorrey_uniform_base
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) {Kjet : ℝ}
    (hjet : ∀ (S : SmoothCcTensor g₀ 0 s),
      ∀ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
        ‖iteratedCovGrad (I := I) gBase 0 s j (SmoothCcTensor.retagEquiv _ gBase _ _ S)‖ ≤
          Kjet * ∑ i ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s i S‖)
    (T : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      morreyUniformConst Λ (baseMorreyConst (I := I) (M := M) gBase 0 s) Kjet
          (Module.finrank ℝ E) s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s j T‖ ^ 2 :=
  fibreMorrey_uniform (I := I) gBase g₀ hΛ hequiv s
    (fibreNormSq_le_baseMorreyConst (I := I) gBase 0 s) hjet T x

end DifferentialGeometry.PDE.RicciFlow

end
