/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Tensor
namespace RSTensor

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.TensorMetricLowering DifferentialGeometry.Tensor0SNabla
    DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.TensorMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
noncomputable def lowerAllSpace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) : Tensor0SSpace (r + s) I x :=
  Tensor0SSpace.ofModel
    (lowerAllUpperIndices (I := I) (M := M) g r s x (TensorRSSpace.toModel A))

omit [T2Space M] in
theorem lowerAllSpace_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) (v : Fin (r + s) → TangentSpace I x) :
    Tensor0SSpace.eval (lowerAllSpace g r s x A) v =
      TensorRSSpace.toModel A
        (separableFormAt (I := I) (M := M) g x r
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v (Fin.castAdd s i))))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v (Fin.natAdd r j))) := by
  rw [Tensor0SSpace.eval_eq]
  calc
    lowerAllSpace g r s x A v =
        Tensor0SSpace.toModel (lowerAllSpace g r s x A)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
      symm
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (Tensor0SSpace.toModel_apply_model_vector
          (T := lowerAllSpace g r s x A)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)))
    _ = _ := by
      rw [lowerAllSpace, Tensor0SSpace.toModel_ofModel, lowerAllUpperIndices_apply]

omit [T2Space M] in
theorem normSqRS_eq_normSq0S_lowerAllSpace
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ) (A : TensorRSSpace r s I x) :
    normSqRS (I := I) (g := g) (x := x) r s A =
      normSq0S (I := I) g x (r + s) (lowerAllSpace g r s x A) := by
  obtain ⟨b, ho⟩ := exists_orthonormal_basis (I := I) g x
  rw [← riemannianFiberNormSq_eq_normSqRS, riemannianFiberNormSq_eq_tensorInnerPointwise,
    normSq0S_identity_eq_sum_sq g x (r + s) b (metricInverseInBasis_of_orthonormal g b ho)]
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame g x (r + s) b ho]
  refine Finset.sum_congr rfl fun J _ => ?_
  change _ = (Tensor0SSpace.eval (lowerAllSpace g r s x A) (fun i => b (J i))) ^ 2
  rw [lowerAllSpace_eval, lowerAllUpperIndices_apply, pow_two]
  rfl

end RSTensor
end Tensor
end DifferentialGeometry
