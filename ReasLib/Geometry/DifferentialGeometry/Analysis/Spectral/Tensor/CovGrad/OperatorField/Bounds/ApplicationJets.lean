/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionLeibnizGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.DifferentiatedTower

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def slotExtendIter (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) :
    ∀ (w : ℕ), SmoothCcTensor g b₀ s₀ → SmoothCcTensor g (b₀ + w) (s₀ + w)
  | 0, C => C
  | (w + 1), C =>
      slotExtend (I := I) (M := M) g (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtendIter_sub (g : SmoothRiemannianMetric I M) (b₀ s₀ w : ℕ)
    (A B : SmoothCcTensor g b₀ s₀) :
    slotExtendIter (I := I) (M := M) g b₀ s₀ w (A - B) =
      slotExtendIter (I := I) (M := M) g b₀ s₀ w A -
        slotExtendIter (I := I) (M := M) g b₀ s₀ w B := by
  induction w with
  | zero => simp only [slotExtendIter]
  | succ w ih =>
      change slotExtend (I := I) (M := M) g (b₀ + w) (s₀ + w)
          (slotExtendIter (I := I) (M := M) g b₀ s₀ w (A - B)) = _
      rw [ih, slotExtend_sub]
      rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
/-- Evaluating an iterated slot extension of an operator with no inputs gives
the product of the first block of arguments against the input tensor and the
remaining block against the original section. -/
theorem slotExtendIter_zero_eval (g : SmoothRiemannianMetric I M)
    (p q : ℕ) (K : SmoothCcTensor g 0 q) (x : M)
    (D : Tensor0SSpace (0 + p) I x) (m : Fin (q + p) → E) :
    Tensor0SSpace.toModel
      ((show Tensor0SSpace (0 + p) I x →L[ℝ] Tensor0SSpace (q + p) I x from
        (slotExtendIter g 0 q p K).toSection x) D) m =
      Tensor0SSpace.toModel D (fun i => m ⟨i.val, by omega⟩) *
        unitModel g q K x (fun i => m ⟨p + i.val, by omega⟩) := by
  unfold unitModel
  induction p with
  | zero =>
    have hD : D = Tensor0SSpace.toModel D (fun i => m ⟨i.val, by omega⟩) •
        unitTensor (I := I) (M := M) x := by
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro v
      beta_reduce
      rw [Tensor0SSpace.toModel_smul, smul_apply,
        unitTensor, Tensor0SSpace.toModel_ofModel, smul_eq_mul]
      change _ = _ * (1 : ℝ)
      rw [mul_one]
      exact congrArg _ (funext fun i => Fin.elim0 i)
    conv_lhs => rw [hD]
    rw [map_smul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
    simp only [Nat.zero_add, Fin.eta, slotExtendIter]
  | succ p ih =>
    have h := slotExtendFib_apply_eval (I := I) (M := M) (0 + p) (q + p) x
      (show Tensor0SSpace (0 + p) I x →L[ℝ] Tensor0SSpace (q + p) I x from
        (slotExtendIter g 0 q p K).toSection x) D (m 0) (Fin.tail m)
    rw [Fin.cons_self_tail] at h
    refine h.trans ?_
    rw [ih, TensorMultilinear.tensor0S_curry_toModel_apply]
    congr 2
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.cons_succ]
        rfl
    · funext i
      apply congrArg m
      apply Fin.ext
      change p + i.val + 1 = p + 1 + i.val
      omega

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem cast_rightProduct_eval {p q n : ℕ} (x : M)
    (h : p + q = n) (D : Tensor0SSpace p I x) (K : Tensor0SSpace q I x) (m : Fin n → E) :
    Tensor0SSpace.toModel
      (cast (congrArg (fun s => Tensor0SSpace s I x) h)
        (Tensor0SSpace.rightProductContinuousLinearMap (I := I) x K D)) m =
      Tensor0SSpace.toModel D (fun i => m ⟨i.val, by omega⟩) *
        Tensor0SSpace.toModel K (fun i => m ⟨p + i.val, by omega⟩) := by
  subst n
  rw [cast_eq, Tensor0SSpace.rightProductContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, Bundle.continuousMultilinearMap.modelProduct_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
/-- Iterated extension of a covariant section acts by tensor product.
The cast only reconciles the two orders of addition in the output rank. -/
theorem slotExtendIter_zero_apply (g : SmoothRiemannianMetric I M)
    (p q : ℕ) (K : SmoothCcTensor g 0 q) (x : M)
    (D : Tensor0SSpace (0 + p) I x) :
    (show Tensor0SSpace (0 + p) I x →L[ℝ] Tensor0SSpace (q + p) I x from
      (slotExtendIter g 0 q p K).toSection x) D =
    cast (congrArg (fun s => Tensor0SSpace s I x) (show (0 + p) + q = q + p by omega))
      (Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 0 + p) (q := q) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace q I x from K.toSection x)
          (unitTensor (I := I) (M := M) x)) D) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  rw [slotExtendIter_zero_eval, cast_rightProduct_eval x
    (show (0 + p) + q = q + p by omega)]
  unfold unitModel
  congr 2
  funext i
  apply congrArg m
  apply Fin.ext
  change p + i.val = (0 + p) + i.val
  omega

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
/-- A covariant section inserted by slot extension acts by an exact tensor product.
No power of the dimension is lost when estimating its action. -/
theorem riemannianFiberNormSq_operatorFieldApply_slotExtendIter
    (g : SmoothRiemannianMetric I M) (p q : ℕ)
    (K : SmoothCcTensor g 0 q) (D : SmoothCcTensor g 0 (0 + p)) (x : M) :
    riemannianFiberNormSq g 0 (q + p) x
        ((operatorFieldApply g (0 + p) (q + p) (slotExtendIter g 0 q p K) D).toSection x) =
      riemannianFiberNormSq g 0 (0 + p) x (D.toSection x) *
        riemannianFiberNormSq g 0 q x (K.toSection x) := by
  rw [TensorMetric.riemannianFiberNormSq_eq_normSq0S_unit,
    TensorMetric.riemannianFiberNormSq_eq_normSq0S_unit,
    TensorMetric.riemannianFiberNormSq_eq_normSq0S_unit,
    operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    slotExtendIter_zero_apply, normSq0S_cast g x (show 0 + p + q = q + p by omega),
    Tensor0SSpace.rightProductContinuousLinearMap_eq_product, normSq0S_prod]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtend_smul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : ℝ) (X : SmoothCcTensor g r s) :
    slotExtend g r s (a • X) = a • slotExtend g r s X := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
    ((a • (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from X.toSection x)).comp
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) = _
  rw [ContinuousLinearMap.smul_comp, map_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtendIter_smul (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (a : ℝ) (X : SmoothCcTensor g r s) :
    slotExtendIter g r s w (a • X) = a • slotExtendIter g r s w X := by
  induction w with
  | zero => rfl
  | succ w ih => rw [slotExtendIter, ih, slotExtend_smul, slotExtendIter]

def operatorFieldApplicationLeibnizTower (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ∀ (p w : ℕ), SmoothCcTensor g 0 (b₀ + w) → SmoothCcTensor g 0 ((s₀ + w) + p)
  | 0, w => fun W =>
      ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C) W
  | (p + 1), w => fun W =>
      covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p w W) -
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p (w + 1) (covGrad (I := I) (M := M) g 0 (b₀ + w) W))

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem DropTower_covGrad_op (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) :
    covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
        (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) =
      operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W +
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
            (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
  change _ = (covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
      (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
      castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
        (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
          (covGrad (I := I) (M := M) g 0 (b₀ + w) W))) + _
  rw [sub_add_cancel]

def DropTowerNormalForm (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) : Prop :=
  ∃ Ψ : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k) ((s₀ + w) + p),
    ∀ W : SmoothCcTensor g 0 (b₀ + w),
      operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W =
        ∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
            (iteratedCovGrad g 0 (b₀ + w) k W)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGrad_dropNormalForm_sum (g : SmoothRiemannianMetric I M) (b₀ s₀ p w : ℕ)
    (Ψ : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k) ((s₀ + w) + p))
    (W : SmoothCcTensor g 0 (b₀ + w)) :
    covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
        (∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
            (iteratedCovGrad g 0 (b₀ + w) k W)) =
      ∑ k ∈ Finset.range (p + 1),
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
            (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k))
            (iteratedCovGrad g 0 (b₀ + w) k W) +
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
            (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k))
            (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) := by
  rw [covGrad_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
    (iteratedCovGrad g 0 (b₀ + w) k W)]
  rw [show covGrad (I := I) (M := M) g 0 ((b₀ + w) + k) (iteratedCovGrad g 0 (b₀ + w) k W) =
      iteratedCovGrad g 0 (b₀ + w) (k + 1) W from (iteratedCovGrad_succ g 0 (b₀ + w) k W).symm]
  rfl

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (g : SmoothRiemannianMetric I M)
    (b₀ s₀ p w k : ℕ)
    (Ψ : SmoothCcTensor g ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p))
    (W : SmoothCcTensor g 0 (b₀ + w)) :
    castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p) Ψ
          (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))) =
      ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
        (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
          (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
          (castCcTensorRank g ((b₀ + (w + 1)) + k)
            (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) Ψ))
        (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) := by
  rw [operatorFieldComposition_castCcTensorRank g 0 (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
    (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) Ψ
    (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))]
  congr 1
  apply eq_of_heq
  refine HEq.trans ?_ (iteratedCovGrad_covGrad_comm_heq g 0 (b₀ + w) k W)
  exact castCcTensorRank_heq g 0 (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
    (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropNormalForm_succ (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p : ℕ)
    (hp : ∀ w, DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C p w) (w : ℕ) :
    DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C (p + 1) w := by
  classical
  obtain ⟨Ψr, hΨr⟩ := hp w
  obtain ⟨Ψr1, hΨr1⟩ := hp (w + 1)
  set Tk : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) := fun k =>
    slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k) -
      castCcTensorSourceRank g ((s₀ + w) + (p + 1))
        (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
        (castCcTensorRank g ((b₀ + (w + 1)) + k)
          (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k))
    with hTk_def
  refine ⟨fun j => match j with
    | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p) (Ψr 0)
    | (k + 1) =>
        (if k + 1 < p + 1 then
            covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1)) else 0)
          + Tk k, ?_⟩
  intro W
  have hrec : operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W =
      covGrad g 0 ((s₀ + w) + p) (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
            (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
    rw [DropTower_covGrad_op (I := I) (M := M) g b₀ s₀ C p w W]; abel
  rw [hrec, hΨr W]
  rw [covGrad_dropNormalForm_sum (I := I) (M := M) g b₀ s₀ p w Ψr W]
  rw [hΨr1 (covGrad g 0 (b₀ + w) W), castCcTensorRank_finset_sum]
  rw [show (∑ k ∈ Finset.range (p + 1),
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p)
            (Ψr1 k)
            (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W)))) =
      ∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
            (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
            (castCcTensorRank g ((b₀ + (w + 1)) + k)
              (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from
    Finset.sum_congr rfl (fun k _ =>
      castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (I := I) (M := M) g b₀ s₀ p w k (Ψr1 k) W)]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j =>
    ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + j) ((s₀ + w) + (p + 1))
      ((match j with
        | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p) (Ψr 0)
        | (k + 1) =>
            (if k + 1 < p + 1 then
                covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
              else 0) + Tk k))
      (iteratedCovGrad g 0 (b₀ + w) j W)) (p + 1)]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          ((if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0) + Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) +
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) (Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [operatorFieldComposition_add_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) (Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) -
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
            (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
            (castCcTensorRank g ((b₀ + (w + 1)) + k)
              (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) from by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hTk_def, operatorFieldComposition_sub_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      ∑ k ∈ Finset.range p,
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from by
    rw [Finset.sum_range_succ]
    rw [ite_eq_right (by omega : ¬ (p + 1 < p + 1)), operatorFieldComposition_zero_left, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < p + 1)]]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
      (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k))
      (iteratedCovGrad g 0 (b₀ + w) k W)) p]
  abel

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropNormalForm_zero (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (w : ℕ) :
    DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C 0 w := by
  refine ⟨fun k => match k with
    | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
    | (_ + 1) => 0, fun W => ?_⟩
  rw [Finset.sum_range_one]
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropTower_normalForm (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p : ℕ) :
    ∀ w : ℕ, DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C p w := by
  induction p with
  | zero => exact fun w => dropNormalForm_zero (I := I) (M := M) g b₀ s₀ C w
  | succ p ih => exact fun w => dropNormalForm_succ (I := I) (M := M) g b₀ s₀ C p ih w

def dropTowerPsi (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) : (p w : ℕ) → (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k)
      ((s₀ + w) + p)
  | 0, w => fun k => match k with
      | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
      | (_ + 1) => 0
  | (p + 1), w => fun j => match j with
      | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p)
          (dropTowerPsi g b₀ s₀ C p w 0)
      | (k + 1) =>
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi g b₀ s₀ C p w (k + 1))
            else 0)
          + (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
              (dropTowerPsi g b₀ s₀ C p w k) -
            castCcTensorSourceRank g ((s₀ + w) + (p + 1))
              (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
              (castCcTensorRank g ((b₀ + (w + 1)) + k)
                (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (dropTowerPsi g b₀ s₀ C p (w + 1) k)))

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTowerPsi_zero (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (w : ℕ) :
    dropTowerPsi (I := I) (M := M) g b₀ s₀ C 0 w =
      fun k => match k with
        | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
        | (_ + 1) => 0 :=
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropTowerPsi_spec (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) :
    operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W =
      ∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
          (iteratedCovGrad g 0 (b₀ + w) k W) := by
  induction p generalizing w W with
  | zero =>
      rw [Finset.sum_range_one]
      change ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + w) (s₀ + w)
          (slotExtendIter (I := I) (M := M) g b₀ s₀ w C) W = _
      rw [iteratedCovGrad_zero]
      rfl
  | succ p ih =>
      have hrec : operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W =
          covGrad g 0 ((s₀ + w) + p) (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
            castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
        rw [DropTower_covGrad_op (I := I) (M := M) g b₀ s₀ C p w W]; abel
      rw [hrec, ih w W, covGrad_dropNormalForm_sum (I := I) (M := M) g b₀ s₀ p w _ W]
      rw [ih (w + 1) (covGrad g 0 (b₀ + w) W), castCcTensorRank_finset_sum]
      rw [show (∑ k ∈ Finset.range (p + 1),
            castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
              (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)
                (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W)))) =
          ∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
                (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
                (castCcTensorRank g ((b₀ + (w + 1)) + k)
                  (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                  (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from
        Finset.sum_congr rfl (fun k _ =>
          castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (I := I) (M := M) g b₀ s₀ p w k
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k) W)]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j =>
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + j) ((s₀ + w) + (p + 1))
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w j)
          (iteratedCovGrad g 0 (b₀ + w) j W)) (p + 1)]
      have hPsi0 : dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w 0 =
          covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w 0) := rfl
      have hPsiSucc : ∀ k : ℕ, dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w (k + 1) =
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
            else 0)
          + (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
              (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) -
            castCcTensorSourceRank g ((s₀ + w) + (p + 1))
              (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
              (castCcTensorRank g ((b₀ + (w + 1)) + k)
                (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k))) := fun k => rfl
      rw [hPsi0]
      have hsplit : (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w (k + 1))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
          (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (if k + 1 < p + 1 then
                  covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
                else 0)
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) +
          ((∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) -
          (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
                (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
                (castCcTensorRank g ((b₀ + (w + 1)) + k)
                  (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                  (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hPsiSucc k, operatorFieldComposition_add_left, operatorFieldComposition_sub_left]
      rw [hsplit]
      rw [show (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (if k + 1 < p + 1 then
                  covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
                else 0)
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
          ∑ k ∈ Finset.range p,
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from by
        rw [Finset.sum_range_succ]
        rw [ite_eq_right (by omega : ¬ (p + 1 < p + 1)), operatorFieldComposition_zero_left, add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < p + 1)]]
      rw [Finset.sum_range_succ' (fun k =>
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
          (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k))
          (iteratedCovGrad g 0 (b₀ + w) k W)) p]
      abel

def dropFibreSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) : ℝ :=
  ⨆ x : M, riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
    ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem dropFibreSup_bddAbove (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) :
    BddAbove (Set.range fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
        ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)) := by
  obtain ⟨K, _, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g
    ((b₀ + w) + k) ((s₀ + w) + p) (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
  exact ⟨K, by rintro _ ⟨x, rfl⟩; exact hK x⟩

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_fibre_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
        ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x) ≤
      dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  le_ciSup (dropFibreSup_bddAbove (I := I) (M := M) g b₀ s₀ C p w k) x

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_nonneg (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) :
    0 ≤ dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  Real.iSup_nonneg fun x => riemannianFiberNormSq_nonneg (I := I) (M := M) g ((b₀ + w) + k)
    ((s₀ + w) + p) x ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_le_of_fibreNormSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) {K : ℝ} (hK_nonneg : 0 ≤ K)
    (hK : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
      ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x) ≤ K) :
    dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k ≤ K :=
  Real.iSup_le hK hK_nonneg

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_spec (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ)
    (W : SmoothCcTensor g 0 ((b₀ + w) + k)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
        ((ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) W).toSection x) ≤
      dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k *
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + k) x (W.toSection x) := by
  rw [operatorFieldComposition_toSection (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) W x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g 0 ((b₀ + w) + k)
    ((s₀ + w) + p) x ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)
    (W.toSection x)) ?_
  exact mul_le_mul_of_nonneg_right (dropFibreSup_fibre_le (I := I) (M := M) g b₀ s₀ C p w k x)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + k) x (W.toSection x))

def dropKappa (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ℕ → ℕ → ℝ :=
  fun p w => (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w
               k

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_eq_explicit (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    dropKappa (I := I) (M := M) g b₀ s₀ C p w =
      (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  rfl

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_nonneg (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    0 ≤ dropKappa (I := I) (M := M) g b₀ s₀ C p w :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => dropFibreSup_nonneg (I := I) (M := M) g b₀ s₀ C p w k)

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_le_of_fibreNormSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (S : ℕ → ℕ → ℕ → ℝ)
    (hS : ∀ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k ≤ S p w k) :
    dropKappa (I := I) (M := M) g b₀ s₀ C p w ≤
      (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), S p w k := by
  rw [dropKappa_eq_explicit]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS) (by positivity)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTower_riemannianFiberNormSq_op_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
        ((operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W).toSection x) ≤
      dropKappa (I := I) (M := M) g b₀ s₀ C p w * ∑ q ∈ Finset.range (p + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
          ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
  set Ck : ℕ → ℝ := fun k => dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k with hCk_def
  have hCk_nn : ∀ k, 0 ≤ Ck k := fun k => dropFibreSup_nonneg (I := I) (M := M) g b₀ s₀ C p w k
  set a : ℕ → ℝ := fun k => riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + k) x
    ((iteratedCovGrad g 0 (b₀ + w) k W).toSection x) with ha_def
  have ha_nn : ∀ k, 0 ≤ a k := fun k =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + k) x _
  rw [dropKappa_eq_explicit, dropTowerPsi_spec (I := I) (M := M) g b₀ s₀ C p w W,
    SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 ((s₀ + w) + p) x
    (Finset.range (p + 1))
    (fun k => (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
      (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
      (iteratedCovGrad g 0 (b₀ + w) k W)).toSection x)) ?_
  rw [Finset.card_range]
  have hsummand : ∀ k ∈ Finset.range (p + 1),
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
          ((ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
            (iteratedCovGrad g 0 (b₀ + w) k W)).toSection x) ≤ Ck k * a k := fun k _ =>
    dropFibreSup_spec (I := I) (M := M) g b₀ s₀ C p w k _ x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsummand) (by positivity)) ?_
  have hCa_le : (∑ k ∈ Finset.range (p + 1), Ck k * a k) ≤
      (∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hCk_nn k)
    exact Finset.single_le_sum (f := a) (fun j _ => ha_nn j) ‹k ∈ Finset.range (p + 1)›
  rw [show ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 from by push_cast; ring]
  calc (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), Ck k * a k
      ≤ (p + 1 : ℝ) * ((∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k) :=
        mul_le_mul_of_nonneg_left hCa_le (by positivity)
    _ = (p + 1 : ℝ) * (∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k :=
      by ring

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_dropTower_jet_bound (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    ∃ kappa : ℝ, 0 ≤ kappa ∧
      ∀ (W : SmoothCcTensor g 0 (b₀ + w)) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
            ((operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W).toSection x) ≤
          kappa * ∑ q ∈ Finset.range (p + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
              ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) :=
  ⟨dropKappa (I := I) (M := M) g b₀ s₀ C p w, dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C p w,
    fun W x => dropTower_riemannianFiberNormSq_op_le (I := I) (M := M) g b₀ s₀ C p w W x⟩

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTower_riemannianFiberNormSq_iteratedCovGrad_grid (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (j : ℕ) :
    ∀ (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + w) + p) + j) x
          ((iteratedCovGrad g 0 ((s₀ + w) + p) j
            (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W)).toSection x) ≤
        (4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p w j *
          ∑ q ∈ Finset.range (p + j + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
              ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
  intro p w W x
  exact DiffBilinOp.riemannianFiberNormSq_iteratedCovGrad_grid_at (g := g) (c := 0)
    (b₀ + ·) (s₀ + ·) (fun _ => rfl) (fun _ => rfl)
    (operatorFieldApplicationLeibnizTower g b₀ s₀ C) (DropTower_covGrad_op g b₀ s₀ C)
    (dropKappa g b₀ s₀ C) (dropKappa_nonneg g b₀ s₀ C) x
    (fun p w W => dropTower_riemannianFiberNormSq_op_le g b₀ s₀ C p w W x) j p w W

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTowerOp_zero_eq_operatorFieldApply (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (W : SmoothCcTensor g 0 b₀) :
    operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C 0 0 W = operatorFieldApply (I := I) (M := M) g b₀
      s₀ C W := by
  change ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + 0) (s₀ + 0)
      (slotExtendIter (I := I) (M := M) g b₀ s₀ 0 C) W = _
  simp only [slotExtendIter, Nat.add_zero]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b₀ s₀ C W]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem operatorFieldApplication_iteratedCovGrad_drop_singleSum_le_explicit (g : SmoothRiemannianMetric I M)
    (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (W : SmoothCcTensor g 0 b₀) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₀ + j) x
        ((iteratedCovGrad g 0 s₀ j (operatorFieldApply (I := I) (M := M) g b₀ s₀ C W)).toSection x)
          ≤
      ((4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) 0 0 j) *
        ∑ q ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b₀ + q) x
            ((iteratedCovGrad g 0 b₀ q W).toSection x) := by
  have hgrid := dropTower_riemannianFiberNormSq_iteratedCovGrad_grid (I := I) (M := M) g b₀ s₀ C j 0 0 W x
  rw [dropTowerOp_zero_eq_operatorFieldApply (I := I) (M := M) g b₀ s₀ C W] at hgrid
  simpa only [Nat.add_zero, Nat.zero_add, mul_assoc] using hgrid

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem operatorFieldApplication_iteratedCovGrad_drop_singleSum_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (W : SmoothCcTensor g 0 b₀) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s₀ + j) x
            ((iteratedCovGrad g 0 s₀ j (operatorFieldApply (I := I) (M := M) g b₀ s₀ C W)).toSection
              x) ≤
          K j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b₀ + q) x
              ((iteratedCovGrad g 0 b₀ q W).toSection x) :=
  ⟨fun j => (4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) 0 0 j,
    fun j => mul_nonneg (by positivity)
      (gridWindowSum_nonneg (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C) 0 0 j),
    fun W j x => operatorFieldApplication_iteratedCovGrad_drop_singleSum_le_explicit (I := I) (M := M) g b₀ s₀ C W j x⟩

end Spectral
end Analysis
end DifferentialGeometry

end
