/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS

open DifferentialGeometry.TensorMetric
  (dualTensorFrameRS exists_tangent_orthonormalBasisRS_with_norm_sum
    fiberNormSqSummand riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

lemma riemannOp_tensorCovRS_frame_expand
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hv_expand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x) :
    riemannOp (tensorCov (I := I) g r s) x v w T =
      ∑ i : Fin n, ∑ j : Fin n,
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T := by
  conv_lhs => rw [hv_expand v, hv_expand w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma fiberNormSqSummand_riemannOp_tensorCovRS_vw_le
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g x r s
        (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J := by
  classical
  rw [riemannOp_tensorCovRS_frame_expand g x r s e hexpand v w T]
  have h := TensorMetric.fiberNormSqSummand_sum_smul_le g x r s
    (Finset.univ : Finset (Fin n × Fin n))
    (fun p => g.inner x (e p.1) v * g.inner x (e p.2) w)
    (fun p => riemannOp (tensorCov (I := I) g r s) x (e p.1) (e p.2) T) e K J
  simpa only [Fintype.sum_prod_type, mul_pow, ← Finset.sum_mul_sum, hpars] using h

lemma riemannianFiberNormSq_riemannOp_tensorCovRS_vw_factor_le
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq g r s x (riemannOp (tensorCov (I := I) g r s) x v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq g r s x
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) := by
  classical
  rw [riemannOp_tensorCovRS_frame_expand g x r s e hexpand v w T]
  have h := TensorMetric.riemannianFiberNormSq_sum_smul_le g x r s
    (Finset.univ : Finset (Fin n × Fin n))
    (fun p => g.inner x (e p.1) v * g.inner x (e p.2) w)
    (fun p => riemannOp (tensorCov (I := I) g r s) x (e p.1) (e p.2) T)
  simpa only [Fintype.sum_prod_type, mul_pow, ← Finset.sum_mul_sum, hpars] using h

lemma sum_riemannianFiberNormSq_riemannOpRS_le_Cx
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq (I := I) (M := M) g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s S n e K J)
    (T : TensorRSSpace r s I x) :
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g r s x
          (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T)) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g r s x
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j)
              (dualTensorFrameRS (I := I) (M := M) g x r s e K J))) *
        riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    TensorMetric.riemannianFiberNormSq_map_le_of_frame g x r s e horth hrepr
      (riemannOp (tensorCov (I := I) g r s) x (e i) (e j)) T

theorem exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovRS_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ (v w : TangentSpace I x) (T : TensorRSSpace r s I x),
        riemannianFiberNormSq (I := I) (M := M) g r s x
            (riemannOp (tensorCov (I := I) g r s) x v w T) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  classical
  obtain ⟨n, e, _, _hn, _, horth, hpars, hexpand, hrepr⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g r s x
  set R := riemannOp (tensorCov (I := I) g r s) x with hR_def
  set Cx : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
      riemannianFiberNormSq (I := I) (M := M) g r s x
        (R (e i) (e j) (dualTensorFrameRS (I := I) (M := M) g x r s e K J)) with hCx_def
  have hCx_nonneg : 0 ≤ Cx := by
    rw [hCx_def]
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun K _ => Finset.sum_nonneg (fun J _ => ?_))))
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _
  refine ⟨Cx, hCx_nonneg, ?_⟩
  intro v w T
  have hvv_nonneg : 0 ≤ g.inner x v v := by
    rw [← hpars v]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hww_nonneg : 0 ≤ g.inner x w w := by
    rw [← hpars w]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvw := riemannianFiberNormSq_riemannOp_tensorCovRS_vw_factor_le
    g x r s e hpars hexpand v w T
  have hCxT : (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g r s x (R (e i) (e j) T)) ≤
      Cx * riemannianFiberNormSq (I := I) (M := M) g r s x T := by
    rw [hCx_def]
    exact sum_riemannianFiberNormSq_riemannOpRS_le_Cx
      (I := I) (M := M) g x r s e horth hrepr T
  calc
    riemannianFiberNormSq (I := I) (M := M) g r s x (R v w T)
        ≤ g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g r s x (R (e i) (e j) T) := hvw
    _ ≤ g.inner x v v * g.inner x w w *
            (Cx * riemannianFiberNormSq (I := I) (M := M) g r s x T) := by
          refine mul_le_mul_of_nonneg_left hCxT ?_
          exact mul_nonneg hvv_nonneg hww_nonneg
    _ = Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g r s x T := by ring

end Elliptic
end Analysis
end DifferentialGeometry

end
