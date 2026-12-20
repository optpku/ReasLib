/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.HilbertSchmidt
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS

/-! # Pointwise composition of tensor operators

The formula for a matrix product in any orthonormal frame gives a squared
fibre norm bound for all input, intermediate and output ranks. -/

open DifferentialGeometry.TensorMetric
  (coframeS exists_tangent_orthonormalBasisRS_with_norm_sum fiberNormSqComponent
   riemannianFiberNormSq riemannianFiberNormSq_eq_sum_component_sq_of_basis
   riemannianFiberNormSq_nonneg tensorS_coframe_expansion)
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma fiberNormSqComponent_comp
    (g : SmoothRiemannianMetric I M) (a b c : ℕ) (x : M)
    (Φx : TensorRSSpace b c I x) (Wx : TensorRSSpace a b I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin a → Fin n) (J : Fin c → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x a c
        (show TensorRSSpace a c I x from
          (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx).comp
            (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from Wx)) n e K J =
      ∑ P : Fin b → Fin n,
        fiberNormSqComponent (I := I) (M := M) g x a b Wx n e K P *
          fiberNormSqComponent (I := I) (M := M) g x b c Φx n e P J := by
  classical
  change (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx)
      ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from Wx)
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin a) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K k)))))
      (fun k => e (J k)) = _
  set wval : Tensor0SSpace b I x :=
    (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from Wx)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin a) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K k)))) with hwval
  have hexp := tensorS_coframe_expansion (I := I) (M := M) g x b e bse hbse horth wval
  conv_lhs => rw [hexp]
  rw [map_sum]
  rw [show (∑ P : Fin b → Fin n,
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx)
          ((wval (fun k : Fin b => e (P k))) • coframeS (I := I) (M := M) g x b e P)) =
      ∑ P : Fin b → Fin n, (wval (fun k : Fin b => e (P k))) •
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx)
          (coframeS (I := I) (M := M) g x b e P) from by
    refine Finset.sum_congr rfl (fun P _ => ?_); rw [map_smul]]
  change Tensor0SSpace.eval
      (∑ P : Fin b → Fin n, (Tensor0SSpace.eval wval (fun k : Fin b => e (P k))) •
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx)
          (coframeS (I := I) (M := M) g x b e P)) (fun k => e (J k)) = _
  rw [Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Tensor0SSpace.eval_smul]
  have hΦcomp : Tensor0SSpace.eval
      ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx)
        (coframeS (I := I) (M := M) g x b e P)) (fun k => e (J k)) =
      fiberNormSqComponent (I := I) (M := M) g x b c Φx n e P J := rfl
  rw [hΦcomp]
  have hwcomp : Tensor0SSpace.eval wval (fun k : Fin b => e (P k)) =
      fiberNormSqComponent (I := I) (M := M) g x a b Wx n e K P := rfl
  rw [hwcomp, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_compRS_le_mul
    (g : SmoothRiemannianMetric I M) (a b c : ℕ) (x : M)
    (Φx : TensorRSSpace b c I x) (Wx : TensorRSSpace a b I x) :
    riemannianFiberNormSq (I := I) (M := M) g a c x
        (show TensorRSSpace a c I x from
          (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φx).comp
            (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from Wx)) ≤
      riemannianFiberNormSq (I := I) (M := M) g b c x Φx *
        riemannianFiberNormSq (I := I) (M := M) g a b x Wx := by
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hreprRS⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum g a b x
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g a c x _ e bse hn hbse horth,
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g b c x _ e bse hn hbse horth,
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g a b x _ e bse hn hbse horth,
    Finset.mul_sum]
  simp_rw [fiberNormSqComponent_comp g a b c x Φx Wx e bse hbse horth]
  refine Finset.sum_le_sum (fun K _ => ?_)
  simpa only [Real.norm_eq_abs, sq_abs] using sum_norm_sq_matrix_action_le
    (fun P : Fin b → Fin n => fiberNormSqComponent g x a b Wx n e K P)
    (fun P J => fiberNormSqComponent g x b c Φx n e P J)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [CompleteSpace E] in
theorem exists_uniform_riemannianFiberNormSq_operatorFieldComposition_le
    (g : SmoothRiemannianMetric I M) (a b c : ℕ) (Φ : SmoothCcTensor g b c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : SmoothCcTensor g a b) (x : M),
      riemannianFiberNormSq g a c x
          ((ccOperatorFieldComp g a b c Φ W).toSection x) ≤
        C * riemannianFiberNormSq g a b x (W.toSection x) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor g b c Φ
  refine ⟨K, hK_nn, fun W x => ?_⟩
  rw [operatorFieldComposition_toSection g a b c Φ W x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul g a b c x
    (Φ.toSection x) (W.toSection x)) ?_
  exact mul_le_mul_of_nonneg_right (hK x)
    (riemannianFiberNormSq_nonneg g a b x (W.toSection x))

end Spectral
end Analysis
end DifferentialGeometry

end
