/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Defs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace TensorMetric

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def tensor0SToTensorRS {s : ℕ} (x : M) (C : Tensor0SSpace s I x) :
    TensorRSSpace 0 s I x :=
  (tensor00Scalar (I := I) (M := M) x).smulRight C

lemma tensor0SAsRS_apply {s : ℕ} (x : M) (C : Tensor0SSpace s I x)
    (τ : Tensor0SSpace 0 I x) :
    (tensor0SToTensorRS (I := I) (M := M) x C :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x) τ =
      tensor00Scalar (I := I) (M := M) x τ • C := by
  change ((tensor00Scalar (I := I) (M := M) x).smulRight C) τ = _
  rw [ContinuousLinearMap.smulRight_apply]

protected lemma Internal.tensor0SToTensorRS_add {s : ℕ} (x : M) (C D : Tensor0SSpace s I x) :
    tensor0SToTensorRS (I := I) (M := M) x (C + D) =
      tensor0SToTensorRS (I := I) (M := M) x C + tensor0SToTensorRS (I := I) (M := M) x D := by
  apply ContinuousLinearMap.ext
  intro u
  change (tensor00Scalar (I := I) (M := M) x u) • (C + D) =
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from tensor0SToTensorRS (I := I) (M := M) x
      C) u +
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from tensor0SToTensorRS (I := I) (M := M) x
      D) u
  rw [tensor0SAsRS_apply, tensor0SAsRS_apply, smul_add]

theorem sq_unit_eval_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 1 I x) (X : TangentSpace I x) :
    (Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from W)
          (unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 ↦ X)) ^ 2 ≤
      g.inner x X X *
        riemannianFiberNormSq (I := I) (M := M) g 0 1 x W := by
  have h := abs_unit_eval_le_sqrt_riemannianFiberNormSq g x W (fun _ => X)
  rw [Fin.prod_univ_one] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (riemannianFiberNormSq_nonneg _ _ _ _ _),
    Real.sq_sqrt (metric_inner_self_nonneg g x X), mul_comm] at hsq
  exact hsq

lemma slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (T : TensorRSSpace 0 (s + 1) I x) (a : Fin n) :
    slot0Curry (I := I) (M := M) g x s e K₀ T a =
      tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) s x
          ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
            (unitZeroSec (I := I) (M := M) x)) (e a)) := by
  unfold slot0Curry tensor0SToTensorRS
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K₀]

theorem riemannianFiberNormSq_succ_eq_sum_tensor0SCurry
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T =
        ∑ a : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (tensor0SToTensorRS (I := I) (M := M) x
              (tensor0SCurry (I := I) (M := M) s x
                ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
                  (unitZeroSec (I := I) (M := M) x)) (e a))) := by
  classical
  obtain ⟨n, e, K₀, hn, hsplit⟩ :=
    riemannianFiberNormSq_succ_eq_sum_slot0Curry (I := I) (M := M) g s x T
  refine ⟨n, e, hn, ?_⟩
  rw [hsplit]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M) g x s e K₀ T a]

theorem riemannianFiberNormSq_three_eq_sum_tensor0SCurry
    (g : SmoothRiemannianMetric I M) (x : M)
    (T : TensorRSSpace 0 3 I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x T =
        ∑ a : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (tensor0SToTensorRS (I := I) (M := M) x
              (tensor0SCurry (I := I) (M := M) 2 x
                ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x)
                  (unitZeroSec (I := I) (M := M) x)) (e a))) :=
  riemannianFiberNormSq_succ_eq_sum_tensor0SCurry (I := I) (M := M) g 2 x T

end TensorMetric
end DifferentialGeometry

namespace DifferentialGeometry.TensorMetric

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

abbrev tensor0SAsRS {s : ℕ} (x : M) (C : Tensor0SSpace s I x) :
    TensorRSSpace 0 s I x :=
  tensor0SToTensorRS (I := I) (M := M) x C

lemma slot0Curry_eq_tensor0SAsRS_curry_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (T : TensorRSSpace 0 (s + 1) I x) (a : Fin n) :
    slot0Curry (I := I) (M := M) g x s e K₀ T a =
      tensor0SAsRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) s x
          ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
            (unitZeroSec (I := I) (M := M) x)) (e a)) :=
  slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec
    (I := I) (M := M) g x s e K₀ T a

end DifferentialGeometry.TensorMetric

end
