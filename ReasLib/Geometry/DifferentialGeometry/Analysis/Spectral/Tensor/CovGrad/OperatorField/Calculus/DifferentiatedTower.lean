/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.Contraction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul)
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

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covGrad_finset_sum {ι : Type*} (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (t : Finset ι) (F : ι → SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s (∑ i ∈ t, F i) =
      ∑ i ∈ t, covGrad (I := I) (M := M) g r s (F i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, covGrad_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, covGrad_add, ih]

def castCcTensorSourceRank {a a' : ℕ} (g : SmoothRiemannianMetric I M) (b : ℕ) (h : a = a')
    (W : SmoothCcTensor g a b) : SmoothCcTensor g a' b :=
  h ▸ W

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem operatorFieldComposition_castCcTensorRank {a a' b b' : ℕ} (g : SmoothRiemannianMetric I M) (r : ℕ)
    (ha : a = a') (hb : b = b')
    (Φ : SmoothCcTensor g a b) (V : SmoothCcTensor g r a) :
    castCcTensorRank g r hb (ccOperatorFieldComp (I := I) (M := M) g r a b Φ V) =
      ccOperatorFieldComp (I := I) (M := M) g r a' b'
        (castCcTensorSourceRank g b' ha (castCcTensorRank g a hb Φ))
        (castCcTensorRank g r ha V) := by
  subst ha; subst hb; rfl

def IsIteratedCovGradNormalForm (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p rr : ℕ), SmoothCcTensor g r rr → SmoothCcTensor g r (rr + p))
    (p rr : ℕ) : Prop :=
  ∃ Ψ : (k : ℕ) → SmoothCcTensor g (rr + k) (rr + p),
    ∀ W : SmoothCcTensor g r rr,
      op p rr W =
        ∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k)
            (iteratedCovGrad g r rr k W)


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGrad_normalForm_sum (g : SmoothRiemannianMetric I M) (r p rr : ℕ)
    (Ψ : (k : ℕ) → SmoothCcTensor g (rr + k) (rr + p)) (W : SmoothCcTensor g r rr) :
    covGrad (I := I) (M := M) g r (rr + p)
        (∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k)
            (iteratedCovGrad g r rr k W)) =
      ∑ k ∈ Finset.range (p + 1),
        (ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + (p + 1))
            (covGrad (I := I) (M := M) g (rr + k) (rr + p) (Ψ k)) (iteratedCovGrad g r rr k W) +
          ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
            (slotExtend (I := I) (M := M) g (rr + k) (rr + p) (Ψ k))
            (iteratedCovGrad g r rr (k + 1) W)) := by
  rw [covGrad_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k) (iteratedCovGrad g r rr k W)]
  rw [show covGrad (I := I) (M := M) g r (rr + k) (iteratedCovGrad g r rr k W) =
      iteratedCovGrad g r rr (k + 1) W from (iteratedCovGrad_succ g r rr k W).symm]
  rfl


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem castRankCc_operatorFieldComposition_iteratedCovGrad_covGrad (g : SmoothRiemannianMetric I M) (r p rr k : ℕ)
    (Ψ : SmoothCcTensor g ((rr + 1) + k) ((rr + 1) + p)) (W : SmoothCcTensor g r rr) :
    castCcTensorRank g r (by omega : (rr + 1) + p = rr + (p + 1))
        (ccOperatorFieldComp (I := I) (M := M) g r ((rr + 1) + k) ((rr + 1) + p) Ψ
          (iteratedCovGrad g r (rr + 1) k (covGrad g r rr W))) =
      ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
        (castCcTensorSourceRank g (rr + (p + 1)) (by omega : (rr + 1) + k = rr + (k + 1))
          (castCcTensorRank g ((rr + 1) + k) (by omega : (rr + 1) + p = rr + (p + 1)) Ψ))
        (iteratedCovGrad g r rr (k + 1) W) := by
  rw [operatorFieldComposition_castCcTensorRank g r (by omega : (rr + 1) + k = rr + (k + 1))
    (by omega : (rr + 1) + p = rr + (p + 1)) Ψ (iteratedCovGrad g r (rr + 1) k (covGrad g r rr W))]
  congr 1
  apply eq_of_heq
  refine HEq.trans ?_ (iteratedCovGrad_covGrad_comm_heq g r rr k W)
  exact castCcTensorRank_heq g r (by omega : (rr + 1) + k = rr + (k + 1))
    (iteratedCovGrad g r (rr + 1) k (covGrad g r rr W))


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem isIteratedCovGradNormalForm_succ (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p rr : ℕ), SmoothCcTensor g r rr → SmoothCcTensor g r (rr + p))
    (covGrad_op : ∀ (p rr : ℕ) (W : SmoothCcTensor g r rr),
      covGrad g r (rr + p) (op p rr W) =
        op (p + 1) rr W +
          castCcTensorRank g r (by omega : (rr + 1) + p = rr + (p + 1))
            (op p (rr + 1) (covGrad g r rr W)))
    (p : ℕ) (hp : ∀ rr, IsIteratedCovGradNormalForm (I := I) (M := M) g r op p rr) (rr : ℕ) :
    IsIteratedCovGradNormalForm (I := I) (M := M) g r op (p + 1) rr := by
  classical
  obtain ⟨Ψr, hΨr⟩ := hp rr
  obtain ⟨Ψr1, hΨr1⟩ := hp (rr + 1)
  set Tk : (k : ℕ) → SmoothCcTensor g (rr + (k + 1)) (rr + (p + 1)) := fun k =>
    slotExtend (I := I) (M := M) g (rr + k) (rr + p) (Ψr k) -
      castCcTensorSourceRank g (rr + (p + 1)) (by omega : (rr + 1) + k = rr + (k + 1))
        (castCcTensorRank g ((rr + 1) + k) (by omega : (rr + 1) + p = rr + (p + 1)) (Ψr1 k))
    with hTk_def
  refine ⟨fun j => match j with
    | 0 => covGrad (I := I) (M := M) g (rr + 0) (rr + p) (Ψr 0)
    | (k + 1) =>
        (if k + 1 < p + 1 then covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1)) else
          0)
          + Tk k, ?_⟩
  intro W
  have hrec : op (p + 1) rr W =
      covGrad g r (rr + p) (op p rr W) -
        castCcTensorRank g r (by omega : (rr + 1) + p = rr + (p + 1))
          (op p (rr + 1) (covGrad g r rr W)) := by
    rw [covGrad_op p rr W]; abel
  rw [hrec, hΨr W]
  rw [covGrad_normalForm_sum (I := I) (M := M) g r p rr Ψr W]
  rw [hΨr1 (covGrad g r rr W), castCcTensorRank_finset_sum]
  rw [show (∑ k ∈ Finset.range (p + 1),
        castCcTensorRank g r (by omega : (rr + 1) + p = rr + (p + 1))
          (ccOperatorFieldComp (I := I) (M := M) g r ((rr + 1) + k) ((rr + 1) + p) (Ψr1 k)
            (iteratedCovGrad g r (rr + 1) k (covGrad g r rr W)))) =
      ∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (castCcTensorSourceRank g (rr + (p + 1)) (by omega : (rr + 1) + k = rr + (k + 1))
            (castCcTensorRank g ((rr + 1) + k) (by omega : (rr + 1) + p = rr + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g r rr (k + 1) W) from
    Finset.sum_congr rfl (fun k _ =>
      castRankCc_operatorFieldComposition_iteratedCovGrad_covGrad (I := I) (M := M) g r p rr k (Ψr1 k) W)]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j =>
    ccOperatorFieldComp (I := I) (M := M) g r (rr + j) (rr + (p + 1))
      ((match j with
        | 0 => covGrad (I := I) (M := M) g (rr + 0) (rr + p) (Ψr 0)
        | (k + 1) =>
            (if k + 1 < p + 1 then covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1))
              else 0) + Tk k))
      (iteratedCovGrad g r rr j W)) (p + 1)]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          ((if k + 1 < p + 1 then covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1))
            else 0) + Tk k)
          (iteratedCovGrad g r rr (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (if k + 1 < p + 1 then covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g r rr (k + 1) W)) +
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1)) (Tk k)
          (iteratedCovGrad g r rr (k + 1) W)) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [operatorFieldComposition_add_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1)) (Tk k)
          (iteratedCovGrad g r rr (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (slotExtend (I := I) (M := M) g (rr + k) (rr + p) (Ψr k))
          (iteratedCovGrad g r rr (k + 1) W)) -
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (castCcTensorSourceRank g (rr + (p + 1)) (by omega : (rr + 1) + k = rr + (k + 1))
            (castCcTensorRank g ((rr + 1) + k) (by omega : (rr + 1) + p = rr + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g r rr (k + 1) W)) from by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hTk_def, operatorFieldComposition_sub_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (if k + 1 < p + 1 then covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g r rr (k + 1) W)) =
      ∑ k ∈ Finset.range p,
        ccOperatorFieldComp (I := I) (M := M) g r (rr + (k + 1)) (rr + (p + 1))
          (covGrad (I := I) (M := M) g (rr + (k + 1)) (rr + p) (Ψr (k + 1)))
          (iteratedCovGrad g r rr (k + 1) W) from by
    rw [Finset.sum_range_succ]
    rw [ite_eq_right (by omega : ¬ (p + 1 < p + 1)), operatorFieldComposition_zero_left, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < p + 1)]]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + (p + 1))
      (covGrad (I := I) (M := M) g (rr + k) (rr + p) (Ψr k)) (iteratedCovGrad g r rr k W)) p]
  abel


omit [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem normalForm_zero (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p rr : ℕ), SmoothCcTensor g r rr → SmoothCcTensor g r (rr + p))
    (rr : ℕ) (Φ₀ : SmoothCcTensor g (rr + 0) (rr + 0))
    (hbase : ∀ W : SmoothCcTensor g r rr,
      op 0 rr W = ccOperatorFieldComp (I := I) (M := M) g r (rr + 0) (rr + 0) Φ₀ W) :
    IsIteratedCovGradNormalForm (I := I) (M := M) g r op 0 rr := by
  refine ⟨fun k => match k with | 0 => Φ₀ | (_ + 1) => 0, fun W => ?_⟩
  rw [hbase W, Finset.sum_range_one]
  rfl


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem normalForm_of_base (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p rr : ℕ), SmoothCcTensor g r rr → SmoothCcTensor g r (rr + p))
    (covGrad_op : ∀ (p rr : ℕ) (W : SmoothCcTensor g r rr),
      covGrad g r (rr + p) (op p rr W) =
        op (p + 1) rr W +
          castCcTensorRank g r (by omega : (rr + 1) + p = rr + (p + 1))
            (op p (rr + 1) (covGrad g r rr W)))
    (Φ₀ : ∀ rr : ℕ, SmoothCcTensor g (rr + 0) (rr + 0))
    (hbase : ∀ (rr : ℕ) (W : SmoothCcTensor g r rr),
      op 0 rr W = ccOperatorFieldComp (I := I) (M := M) g r (rr + 0) (rr + 0) (Φ₀ rr) W)
    (p : ℕ) : ∀ rr : ℕ, IsIteratedCovGradNormalForm (I := I) (M := M) g r op p rr := by
  induction p with
  | zero => exact fun rr => normalForm_zero (I := I) (M := M) g r op rr (Φ₀ rr) (hbase rr)
  | succ p ih => exact fun rr => isIteratedCovGradNormalForm_succ (I := I) (M := M) g r op covGrad_op p ih rr


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_jet_bound_of_normalForm (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p rr : ℕ), SmoothCcTensor g r rr → SmoothCcTensor g r (rr + p))
    (p rr : ℕ) (hNF : IsIteratedCovGradNormalForm (I := I) (M := M) g r op p rr) :
    ∃ kappa : ℝ, 0 ≤ kappa ∧
      ∀ (W : SmoothCcTensor g r rr) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g r (rr + p) x ((op p rr W).toSection x) ≤
          kappa * ∑ q ∈ Finset.range (p + 1),
            riemannianFiberNormSq (I := I) (M := M) g r (rr + q) x
              ((iteratedCovGrad g r rr q W).toSection x) := by
  classical
  obtain ⟨Ψ, hΨ⟩ := hNF
  choose C hC_nn hC using fun k =>
    exists_uniform_riemannianFiberNormSq_operatorFieldComposition_le (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k)
  refine ⟨(p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), C k,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hC_nn k), fun W x => ?_⟩
  set a : ℕ → ℝ := fun k => riemannianFiberNormSq (I := I) (M := M) g r (rr + k) x
    ((iteratedCovGrad g r rr k W).toSection x) with ha_def
  have ha_nn : ∀ k, 0 ≤ a k := fun k =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r (rr + k) x _
  rw [hΨ W, SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g r (rr + p) x
    (Finset.range (p + 1))
    (fun k => (ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k)
      (iteratedCovGrad g r rr k W)).toSection x)) ?_
  rw [Finset.card_range]
  have hsummand : ∀ k ∈ Finset.range (p + 1),
      riemannianFiberNormSq (I := I) (M := M) g r (rr + p) x
          ((ccOperatorFieldComp (I := I) (M := M) g r (rr + k) (rr + p) (Ψ k)
            (iteratedCovGrad g r rr k W)).toSection x) ≤ C k * a k := fun k _ => hC k _ x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsummand) (by positivity)) ?_
  have hCa_le : (∑ k ∈ Finset.range (p + 1), C k * a k) ≤
      (∑ k ∈ Finset.range (p + 1), C k) * ∑ k ∈ Finset.range (p + 1), a k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hC_nn k)
    exact Finset.single_le_sum (f := a) (fun j _ => ha_nn j) ‹k ∈ Finset.range (p + 1)›
  rw [show ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 from by push_cast; ring]
  calc (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), C k * a k
      ≤ (p + 1 : ℝ) * ((∑ k ∈ Finset.range (p + 1), C k) * ∑ k ∈ Finset.range (p + 1), a k) :=
        mul_le_mul_of_nonneg_left hCa_le (by positivity)
    _ = (p + 1 : ℝ) * (∑ k ∈ Finset.range (p + 1), C k) * ∑ k ∈ Finset.range (p + 1), a k := by ring

end Spectral
end Analysis
end DifferentialGeometry

end
