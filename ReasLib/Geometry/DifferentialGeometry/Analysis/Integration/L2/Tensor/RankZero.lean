/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.LinearMap
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.RankZero
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Field

/-! # Scalar functions as tensors of type (0, 0)

The inner product on smooth tensors of type (0, 0) is ordinary scalar integration.
Completion identifies the two Hilbert spaces without choosing a spectral basis.
-/

open DifferentialGeometry.TensorMetric (lowerAllUpperIndices_apply separableFormAt
  separableFormAt_apply tensorInnerPointwise tensorInnerPointwise_0s_zero_arity)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Integral
namespace L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma tensorEval_zero_zero_scalar0
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
      (1 : ℝ))) Fin.elim0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x := by
  unfold TensorRSField.scalar0 TensorRSField.rs0
  simp only [SmoothCcTensor.toFun_apply, Tensor0SField.toScalarField]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma separableForm_zero_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v : Fin 0 → E) (w : Fin 0 → E) :
    (separableFormAt (I := I) (M := M) g x 0) v w = 1 := by
  rw [separableFormAt_apply]
  simp

omit [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma tensorInnerPointwise_smooth_zero_zero
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 0 x (S.toFun x) (T.toFun x) =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x *
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) T.toSection x := by
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_zero_arity]
  rw [lowerAllUpperIndices_apply]
  rw [lowerAllUpperIndices_apply]
  have hS : (separableFormAt (I := I) (M := M) g x 0
        (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i))) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
    apply ContinuousMultilinearMap.ext
    intro w
    exact separableForm_zero_apply (I := I) (M := M) g x
      (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i)) w
  rw [hS]
  change ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ))) Fin.elim0 *
      ((T.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
        (1 : ℝ))) Fin.elim0 =
    TensorRSField.scalar0 S.toSection x * TensorRSField.scalar0 T.toSection x
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g S x]
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g T x]

omit [I.Boundaryless] [CompactSpace M] in
theorem tensorL2Inner_zero_zero_eq_integral_scalar0_mul
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) :
    tensorL2Inner (I := I) (M := M) g 0 0 S.toFun T.toFun =
      ∫ x,
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x *
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) T.toSection x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold tensorL2Inner
  apply integral_congr_ae
  filter_upwards with x
  exact tensorInnerPointwise_smooth_zero_zero (I := I) (M := M) g S T x

noncomputable def scalar0Cc
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) : SmoothScalar g :=
  ⟨TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection,
    TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) S.toSection⟩

private noncomputable def scalar0CcLinear
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 0 →ₗ[ℝ] SmoothScalar g where
  toFun := scalar0Cc g
  map_add' := by
    intro S T
    apply SmoothScalar.ext
    funext x
    simp [scalar0Cc]
  map_smul' := by
    intro c S
    apply SmoothScalar.ext
    funext x
    simp [scalar0Cc]

noncomputable def scalarCcLift
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) : SmoothCcTensor g 0 0 where
  toSection := (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f.toFun f.smooth).toTensorRSField ∞
  hasCompactSupport := IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (subset_univ _)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem scalar0Cc_scalarCcLift
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) :
    scalar0Cc g (scalarCcLift g f) = f := by
  apply SmoothScalar.ext
  funext x
  have h : TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
      ((Tensor0SField.fromScalarField ∞ f.toFun f.smooth).toTensorRSField ∞) =
      f.toFun := by
    unfold TensorRSField.scalar0
    rw [TensorRSField.rs0_toRS0]
    exact Tensor0SField.toScalarField_fromScalarField ∞ f.toFun f.smooth
  exact congrFun h x

private def scalar0ToLp (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 0 →ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ((smoothToLp g).toLinearMap.comp (scalar0CcLinear g)).isometryOfInner (by
    intro S T
    change ⟪smoothToLp g (scalar0Cc g S), smoothToLp g (scalar0Cc g T)⟫_ℝ =
      tensorL2Inner g 0 0 S.toFun T.toFun
    rw [smoothToLp_inner_eq_integral_mul, tensorL2Inner_zero_zero_eq_integral_scalar0_mul]
    rfl)

/-- Canonical scalar realization of the tensor L² space in rank zero. -/
def tensor00ScalarL2Equiv (g : SmoothRiemannianMetric I M) :
    TensorL2 0 0 g ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  LinearIsometryEquiv.ofSurjective (scalar0ToLp g).fromCompletion (by
    have hd : DenseRange (scalar0ToLp g).fromCompletion := by
      refine Dense.mono ?_ (denseRange_smoothToLp g)
      rintro _ ⟨f, rfl⟩
      refine ⟨↑(scalarCcLift g f), ?_⟩
      rw [LinearIsometry.fromCompletion_apply_coe]
      change smoothToLp g (scalar0Cc g (scalarCcLift g f)) = _
      rw [scalar0Cc_scalarCcLift]
    have hc : IsClosed (range (scalar0ToLp g).fromCompletion) :=
      (scalar0ToLp g).fromCompletion.isometry.isUniformInducing.isComplete_range.isClosed
    exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq))

@[simp] theorem tensor00ScalarL2Equiv_toL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    tensor00ScalarL2Equiv g (SmoothCcTensor.toL2 S) = smoothToLp g (scalar0Cc g S) :=
  (scalar0ToLp g).fromCompletion_apply_coe S

@[simp] theorem tensor00ScalarL2Equiv_scalarCcLift
    (g : SmoothRiemannianMetric I M) (u : SmoothScalar g) :
    tensor00ScalarL2Equiv g (SmoothCcTensor.toL2 (scalarCcLift g u)) = smoothToLp g u := by
  rw [tensor00ScalarL2Equiv_toL2, scalar0Cc_scalarCcLift]

@[simp] theorem tensor00ScalarL2Equiv_symm_smoothToLp
    (g : SmoothRiemannianMetric I M) (u : SmoothScalar g) :
    (tensor00ScalarL2Equiv g).symm (smoothToLp g u) = SmoothCcTensor.toL2 (scalarCcLift g u) := by
  apply (tensor00ScalarL2Equiv g).injective
  rw [LinearIsometryEquiv.apply_symm_apply, tensor00ScalarL2Equiv_scalarCcLift]

end L2
end Integral
end DifferentialGeometry

end
