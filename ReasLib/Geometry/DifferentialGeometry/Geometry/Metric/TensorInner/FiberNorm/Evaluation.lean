/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism

/-! # Evaluation of mixed tensors in the intrinsic metric -/

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.TensorMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma coframeS_eq_basisTensor0S
    (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    {r : ℕ} (K : Fin r → Fin n) :
    coframeS g x r b K = basisTensor0S (I := I) b K := by
  apply ext0S_basis (I := I) b
  intro J
  rw [component0S_apply, basisTensor0S_component, coframeS_apply]
  simp_rw [ho]
  by_cases h : K = J
  · subst J
    simp
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The orthonormal-component norm is the tensor Hilbert–Schmidt norm. -/
theorem riemannianFiberNormSq_eq_normSqRS
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (W : TensorRSSpace r s I x) :
    riemannianFiberNormSq g r s x W = normSqRS (I := I) (g := g) (x := x) r s W := by
  obtain ⟨b, ho⟩ := exists_orthonormal_basis (I := I) g x
  rw [normSqRS_identity_eq_componentL2SqRS g x r s b (metricInverseInBasis_of_orthonormal g b ho),
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g r s x W b b rfl (fun _ => rfl) ho]
  unfold componentL2SqRS
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => ?_
  rw [fiberNormSqComponent_eq_toModel_coframe, coframeS_eq_basisTensor0S g x b ho,
    Tensor0SSpace.toModel_apply_model_vector, componentRSField_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

lemma coframeS_zero_eq_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n) :
    coframeS (I := I) (M := M) g x 0 e K₀ = unitZeroSec (I := I) (M := M) x := by
  classical
  apply tensor0SSpace_ext (𝕜 := ℝ) 0 x
  intro u
  rw [coframeS_apply (I := I) (M := M) g x 0 e K₀ u]
  rw [Fin.prod_univ_zero]
  change 1 = Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (u i))
  rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.constOfIsEmpty_apply]

/-- Evaluation at the unit of the rank-zero tensor space is an isometry. -/
theorem riemannianFiberNormSq_eq_normSq0S_unit
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (W : TensorRSSpace 0 s I x) :
    riemannianFiberNormSq g 0 s x W =
      normSq0S (I := I) g x s (W (unitZeroSec (I := I) x)) := by
  obtain ⟨b, ho⟩ := exists_orthonormal_basis (I := I) g x
  rw [normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b ho),
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g 0 s x W b b rfl (fun _ => rfl) ho,
    Fintype.sum_unique]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [fiberNormSqComponent_eq_toModel_coframe, coframeS_zero_eq_unitZeroSec,
    Tensor0SSpace.toModel_apply_model_vector, component0S_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem abs_eval_le_sqrt_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (x : M) (W : TensorRSSpace r s I x)
    (T : Tensor0SSpace r I x) (v : Fin s → TangentSpace I x) :
    |W T v| ≤ Real.sqrt (riemannianFiberNormSq g r s x W) * Real.sqrt (normSq0S g x r T) *
      ∏ i, Real.sqrt (g.inner x (v i) (v i)) := by
  rw [riemannianFiberNormSq_eq_normSqRS]
  exact (abs_apply_le_norm0S g x s (W T) v).trans
    (mul_le_mul_of_nonneg_right (sqrt_normSqRS_apply g W T)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))

theorem abs_unit_eval_le_sqrt_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) {s : ℕ} (x : M) (W : TensorRSSpace 0 s I x)
    (v : Fin s → TangentSpace I x) :
    |W (unitZeroSec (I := I) x) v| ≤ Real.sqrt (riemannianFiberNormSq g 0 s x W) *
      ∏ i, Real.sqrt (g.inner x (v i) (v i)) := by
  rw [riemannianFiberNormSq_eq_normSq0S_unit]
  exact abs_apply_le_norm0S g x s _ v

theorem coframeS_one_eq_g0FlatCLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 1 → Fin n) :
    coframeS (I := I) (M := M) g₀ x 1 e K = g0FlatCLM (I := I) g₀ x (e (K 0)) := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply, cotangentToDual_apply,
    cotangentToDual_apply]
  rw [show coframeS (I := I) (M := M) g₀ x 1 e K (fun _ : Fin 1 => w) =
      ∏ k : Fin 1, g₀.inner x (e (K k)) w from coframeS_apply (I := I) (M := M) g₀ x 1 e K _]
  rw [Fin.prod_univ_one]
  rw [g0FlatCLM_apply, dualToCotangent_apply]
  rfl

theorem normSq0S_g0FlatCLM
    (g : SmoothRiemannianMetric I M) (x : M) (d : TangentSpace I x) :
    normSq0S g x 1 (g0FlatCLM (I := I) g x d) = g.inner x d d := by
  obtain ⟨n, e, b, hn, he, ho, hp, _, _⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) g 1 0 x
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [he] using ho
  rw [normSq0S_one_identity_eq_sum g x b (metricInverseInBasis_of_orthonormal g b hb), ← hp d]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := cotangentToDual_g0FlatCLM (I := I) g x d (e i)
  rw [cotangentToDual_apply] at hd
  rw [he i, Matrix.vec_single_eq_const, hd, g.symm x d (e i)]

theorem abs_flat_eval_le_sqrt_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) {s : ℕ} (x : M) (W : TensorRSSpace 1 s I x)
    (d : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    |W (g0FlatCLM (I := I) g x d) v| ≤
      Real.sqrt (riemannianFiberNormSq g 1 s x W) * Real.sqrt (g.inner x d d) *
        ∏ i, Real.sqrt (g.inner x (v i) (v i)) := by
  simpa only [normSq0S_g0FlatCLM] using
    abs_eval_le_sqrt_riemannianFiberNormSq g x W (g0FlatCLM (I := I) g x d) v

end DifferentialGeometry.TensorMetric
