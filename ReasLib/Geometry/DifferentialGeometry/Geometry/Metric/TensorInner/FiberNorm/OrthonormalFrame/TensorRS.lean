/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner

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

noncomputable def coframeS
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin s → Fin n) :
    Tensor0SSpace s I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).symm
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin s) ℝ).compContinuousLinearMap
      (fun k : Fin s => g.inner x (e (J k))))

omit [FiniteDimensional ℝ E] in
lemma coframeS_apply
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin s → Fin n)
    (u : Fin s → TangentSpace I x) :
    coframeS (I := I) (M := M) g x s e J u =
      ∏ k : Fin s, g.inner x (e (J k)) (u k) := by
  unfold coframeS
  change Tensor0SSpace.eval
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin s) ℝ).compContinuousLinearMap
          (fun k : Fin s => g.inner x (e (J k))))) u = _
  rw [Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

omit [FiniteDimensional ℝ E] in
theorem fiberNormSqComponent_eq_toModel_coframe
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s S n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from S)
          (coframeS (I := I) (M := M) g x r e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
  unfold fiberNormSqComponent
  rw [Tensor0SSpace.toModel_apply_model_vector]
  unfold coframeS
  simp only [Tensor0SSpace.eval_eq, ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
lemma tensorS_coframe_expansion
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (A : Tensor0SSpace s I x) :
    A = ∑ J : Fin s → Fin n,
      (A (fun k : Fin s => e (J k))) • coframeS (I := I) (M := M) g x s e J := by
  classical
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro u
  let Acmm : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ := A
  let Rcmm : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ :=
    ∑ J : Fin s → Fin n,
      (A (fun k : Fin s => e (J k))) • coframeS (I := I) (M := M) g x s e J
  suffices h : Acmm.toMultilinearMap = Rcmm.toMultilinearMap by
    exact congrArg
      (fun (T : MultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ) => T u) h
  refine Module.Basis.ext_multilinear (e := fun _ : Fin s => bse) ?_
  intro v
  have hbtuple : (fun i : Fin s => bse (v i)) = (fun i : Fin s => e (v i)) := by
    funext i; rw [hbse (v i)]
  change Acmm (fun i : Fin s => bse (v i)) = Rcmm (fun i : Fin s => bse (v i))
  rw [hbtuple]
  have hRHS_eval : Rcmm (fun i : Fin s => e (v i)) =
      ∑ J : Fin s → Fin n,
        (A (fun k : Fin s => e (J k))) *
          coframeS (I := I) (M := M) g x s e J (fun i : Fin s => e (v i)) := by
    change (∑ J : Fin s → Fin n,
          (A (fun k : Fin s => e (J k))) • coframeS (I := I) (M := M) g x s e J)
        (fun i : Fin s => e (v i)) = _
    rw [sum_apply]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [smul_apply, smul_eq_mul]
  change Acmm (fun i : Fin s => e (v i)) = _
  rw [hRHS_eval]
  simp only [coframeS_apply, horth, Fintype.prod_boole, ← funext_iff]
  simp [Acmm]
  rfl

lemma riemannianFiberNormSq_eq_sum_componentRS_sq
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq (I := I) (M := M) g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s S n e K J)
    (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x T =
      ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x r s T n e K J) ^ 2 := by
  classical
  rw [hrepr T]
  refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
  rw [fiberNormSqSummand_eq_component_sq]

lemma riemannianFiberNormSq_eq_sum_componentS_sq
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hrepr : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)
    (T : TensorRSSpace 0 s I x) (K₀ : Fin 0 → Fin n) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x T =
      ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 0 s T n e K₀ J) ^ 2 := by
  classical
  rw [riemannianFiberNormSq_eq_sum_componentRS_sq g x 0 s e hrepr T, Fintype.sum_unique]
  rw [Subsingleton.elim (default : Fin 0 → Fin n) K₀]

omit [FiniteDimensional ℝ E] in
/-- Cauchy–Schwarz for the squared component of a finite tensor combination. -/
lemma fiberNormSqSummand_sum_smul_le
    {ι : Type*} (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    (t : Finset ι) (c : ι → ℝ) (T : ι → TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand g x r s (∑ i ∈ t, c i • T i) n e K J ≤
      (∑ i ∈ t, c i ^ 2) * ∑ i ∈ t, fiberNormSqSummand g x r s (T i) n e K J := by
  simp only [fiberNormSqSummand_eq_component_sq, fiberNormSqComponent_sum,
    fiberNormSqComponent_smul]
  exact Finset.sum_mul_sq_le_sq_mul_sq t c
    (fun i => fiberNormSqComponent g x r s (T i) n e K J)

/-- A finite tensor combination is controlled by its coefficient energy and the
sum of the squared fibre norms, independently of the tensor ranks. -/
lemma riemannianFiberNormSq_sum_smul_le
    {ι : Type*} (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    (t : Finset ι) (c : ι → ℝ) (T : ι → TensorRSSpace r s I x) :
    riemannianFiberNormSq g r s x (∑ i ∈ t, c i • T i) ≤
      (∑ i ∈ t, c i ^ 2) * ∑ i ∈ t, riemannianFiberNormSq g r s x (T i) := by
  obtain ⟨n, e, _, _, _, _, _, _, hrepr⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum g r s x
  simp_rw [hrepr]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun J _ =>
    fiberNormSqSummand_sum_smul_le g x r s t c T e K J

noncomputable def tensorEvalAtFrame
    (x : M) (r : ℕ) {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) :
    Tensor0SSpace r I x →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap
      ({ toFun := fun f : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ =>
            f (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K k)))
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ →ₗ[ℝ] ℝ)).comp
    (Tensor0SSpace.toModelL (I := I) r x)

lemma tensorEvalAtFrame_apply
    (x : M) (r : ℕ) {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n)
    (τ : Tensor0SSpace r I x) :
    tensorEvalAtFrame (I := I) (M := M) x r e K τ = τ (fun k => e (K k)) := by
  unfold tensorEvalAtFrame
  rw [ContinuousLinearMap.comp_apply, Tensor0SSpace.toModelL_apply]
  change Tensor0SSpace.toModel τ
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K k))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

noncomputable def dualTensorFrameRS
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n) :
    TensorRSSpace r s I x :=
  (tensorEvalAtFrame (I := I) (M := M) x r e K).smulRight
    (coframeS (I := I) (M := M) g x s e J)

lemma dualTensorFrameRS_apply
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n)
    (τ : Tensor0SSpace r I x) :
    (dualTensorFrameRS (I := I) (M := M) g x r s e K J :
        Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) τ =
      tensorEvalAtFrame (I := I) (M := M) x r e K τ •
        coframeS (I := I) (M := M) g x s e J := by
  unfold dualTensorFrameRS
  rw [ContinuousLinearMap.smulRight_apply]

lemma fiberNormSqComponent_dualTensorFrameRS
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin r → Fin n) (J : Fin s → Fin n)
    (K' : Fin r → Fin n) (J' : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s
        (dualTensorFrameRS (I := I) (M := M) g x r s e K J) n e K' J' =
      (∏ k : Fin r, (if K' k = K k then (1 : ℝ) else 0)) *
        ∏ l : Fin s, (if J l = J' l then (1 : ℝ) else 0) := by
  classical
  let ωK : Tensor0SSpace r I x :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K' k))))
  change Tensor0SSpace.eval
      ((dualTensorFrameRS (I := I) (M := M) g x r s e K J :
        Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) ωK)
      (fun k : Fin s => e (J' k)) = _
  rw [dualTensorFrameRS_apply (I := I) (M := M) g x r s e K J ωK]
  have hscalar : tensorEvalAtFrame (I := I) (M := M) x r e K ωK =
      ∏ k : Fin r, (if K' k = K k then (1 : ℝ) else 0) := by
    rw [tensorEvalAtFrame_apply (I := I) (M := M) x r e K]
    change Tensor0SSpace.eval
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K' k))))) (fun k => e (K k)) = _
    rw [Tensor0SSpace.eval_fiber_equiv_symm,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [horth (K' k) (K k)]
  rw [hscalar]
  rw [Tensor0SSpace.eval_smul, smul_eq_mul]
  rw [Tensor0SSpace.eval_eq]
  rw [coframeS_apply (I := I) (M := M) g x s e J (fun l : Fin s => e (J' l))]
  congr 1
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [horth (J l) (J' l)]

/-- A frame which computes the fibre norm detects equality of tensors. -/
theorem tensorRS_ext_of_components
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand g x r s S n e K J)
    {S T : TensorRSSpace r s I x}
    (h : ∀ K J, fiberNormSqComponent g x r s S n e K J =
      fiberNormSqComponent g x r s T n e K J) : S = T := by
  have hz : riemannianFiberNormSq g r s x (S - T) = 0 := by
    rw [hrepr, sub_eq_add_neg, ← neg_one_smul ℝ T]
    simp only [fiberNormSqSummand_eq_component_sq, fiberNormSqComponent_add,
      fiberNormSqComponent_smul, h, neg_one_mul, add_neg_cancel]
    simp
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise] at hz
  apply sub_eq_zero.mp
  apply TensorRSSpace.toModel_injective (𝕜 := ℝ) (E := E) (I := I) (M := M)
  exact ((tensorInnerPointwise_eq_zero_iff (I := I) g r s x _).mp hz).trans
    (map_zero _).symm

/-- Orthogonality and the squared norm identity suffice for reconstruction.
In particular rank zero needs no separate choice of a tangent basis. -/
lemma tensorRS_dualFrame_expansion
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand g x r s S n e K J)
    (T : TensorRSSpace r s I x) :
    T = ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
      (fiberNormSqComponent g x r s T n e K J) • dualTensorFrameRS g x r s e K J := by
  classical
  refine tensorRS_ext_of_components g x r s e hrepr ?_
  intro K J
  simp only [fiberNormSqComponent_sum, fiberNormSqComponent_smul,
    fiberNormSqComponent_dualTensorFrameRS g x r s e horth,
    Fintype.prod_boole, ← funext_iff]
  simp [mul_ite]

/-- The squared norm of a linear image is bounded by its squared frame values.
The input and output tensors may have different ranks. -/
theorem riemannianFiberNormSq_map_le_of_frame
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand g x r s S n e K J)
    {p q : ℕ} (A : TensorRSSpace r s I x →L[ℝ] TensorRSSpace p q I x)
    (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq g p q x (A T) ≤
      (∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        riemannianFiberNormSq g p q x (A (dualTensorFrameRS g x r s e K J))) *
      riemannianFiberNormSq g r s x T := by
  classical
  have h := riemannianFiberNormSq_sum_smul_le g x p q
    (Finset.univ : Finset ((Fin r → Fin n) × (Fin s → Fin n)))
    (fun k => fiberNormSqComponent g x r s T n e k.1 k.2)
    (fun k => A (dualTensorFrameRS g x r s e k.1 k.2))
  conv_lhs => rw [tensorRS_dualFrame_expansion g x r s e horth hrepr T]
  simp only [map_sum, map_smul]
  rw [mul_comm, riemannianFiberNormSq_eq_sum_componentRS_sq g x r s e hrepr T]
  simpa only [Fintype.sum_prod_type] using h

theorem riemannianFiberNormSq_eq_sum_component_sq_of_basis
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g r s x S =
      ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x r s S n e K J) ^ 2 := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x S]
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g r s x e bse hn hbse horth S S]
  refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
  rw [pow_two]

end TensorMetric
end DifferentialGeometry

end
