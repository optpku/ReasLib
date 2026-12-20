/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.SlotExtension.Parallelism
open DifferentialGeometry.Analysis.Spectral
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
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

def operatorFieldApplicationLeibnizPsi (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∀ (i k : ℕ), SmoothCcTensor g (b + k) (c + i)
  | 0, k => match k with
      | 0 => Φ
      | (_ + 1) => 0
  | (i + 1), k => match k with
      | 0 => covGrad (I := I) (M := M) g (b + 0) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i 0)
      | (j + 1) =>
          (if j + 1 < i + 1 then
              covGrad (I := I) (M := M) g (b + (j + 1)) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i (j + 1))
            else 0) +
            slotExtend g (b + j) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i j)


private theorem covGrad_operatorFieldApplicationLeibniz_sum (g : SmoothRiemannianMetric I M) (a b c i : ℕ)
    (Ψ : (k : ℕ) → SmoothCcTensor g (b + k) (c + i)) (W : SmoothCcTensor g a b) :
    covGrad (I := I) (M := M) g a (c + i)
        (∑ k ∈ Finset.range (i + 1),
          ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + i) (Ψ k)
            (iteratedCovGrad g a b k W)) =
      ∑ k ∈ Finset.range (i + 1),
        (ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
            (covGrad (I := I) (M := M) g (b + k) (c + i) (Ψ k)) (iteratedCovGrad g a b k W) +
          ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
            (slotExtend (I := I) (M := M) g (b + k) (c + i) (Ψ k))
            (iteratedCovGrad g a b (k + 1) W)) := by
  rw [covGrad_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g a (b + k) (c + i) (Ψ k) (iteratedCovGrad g a b k W)]
  rw [show covGrad (I := I) (M := M) g a (b + k) (iteratedCovGrad g a b k W) =
      iteratedCovGrad g a b (k + 1) W from (iteratedCovGrad_succ g a b k W).symm]
  congr 1


omit [BoundarylessManifold I M] in
private theorem operatorFieldApplicationLeibnizPsi_succ_zero (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) 0 =
      covGrad (I := I) (M := M) g (b + 0) (c + i) (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0) :=
  rfl


omit [BoundarylessManifold I M] in
theorem operatorFieldApplicationLeibnizPsi_succ_succ (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i j : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (j + 1) =
      (if j + 1 < i + 1 then
          covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
        else 0) +
        slotExtend g (b + j) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i j) :=
  rfl

omit [BoundarylessManifold I M] in
/-- The term of order zero in the argument differentiates only the coefficient. -/
theorem operatorFieldApplicationLeibnizPsi_zero_right (g : SmoothRiemannianMetric I M)
    (b c : ℕ) (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi g b c Φ i 0 = iteratedCovGrad g b c i Φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change covGrad g b (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i 0) = _
    rw [ih]
    rfl

omit [BoundarylessManifold I M] in
/-- When all derivatives fall on the argument, the coefficient acts on the
original slots and leaves each derivative slot fixed. -/
theorem operatorFieldApplicationLeibnizPsi_diag (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi g b c Φ i i = slotExtendIter g b c i Φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [operatorFieldApplicationLeibnizPsi_succ_succ, ite_eq_right (lt_irrefl _), zero_add, ih]
    rfl


theorem iteratedCovGrad_operatorFieldComposition_eq (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (i : ℕ) :
    iteratedCovGrad (I := I) g a c i (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) =
      ∑ k ∈ Finset.range (i + 1),
        ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)
          (iteratedCovGrad (I := I) g a b k W) := by
  classical
  induction i with
  | zero =>
      rw [iteratedCovGrad_zero, Finset.sum_range_one, iteratedCovGrad_zero]
      rfl
  | succ i ih =>
      rw [iteratedCovGrad_succ, ih]
      rw [covGrad_operatorFieldApplicationLeibniz_sum (I := I) (M := M) g a b c i
        (fun k => operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k) W]
      rw [show (∑ k ∈ Finset.range (i + 1),
            (ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
                (covGrad (I := I) (M := M) g (b + k) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
                (iteratedCovGrad g a b k W) +
              ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
                (slotExtend (I := I) (M := M) g (b + k) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
                (iteratedCovGrad g a b (k + 1) W))) =
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
              (covGrad (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b k W)) +
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (slotExtend (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b (k + 1) W)) from Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j =>
        ccOperatorFieldComp (I := I) (M := M) g a (b + j) (c + (i + 1))
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) j)
          (iteratedCovGrad g a b j W)) (i + 1)]
      rw [show (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (k + 1))
              (iteratedCovGrad g a b (k + 1) W)) =
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (if k + 1 < i + 1 then
                  covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1))
                else 0)
              (iteratedCovGrad g a b (k + 1) W)) +
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (slotExtend (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b (k + 1) W)) from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [operatorFieldApplicationLeibnizPsi_succ_succ]
        rw [operatorFieldComposition_add_left]]
      rw [show (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (if k + 1 < i + 1 then
                  covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1))
                else 0)
              (iteratedCovGrad g a b (k + 1) W)) =
          ∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1)))
              (iteratedCovGrad g a b (k + 1) W) from by
        rw [Finset.sum_range_succ]
        rw [ite_eq_right (by omega : ¬ (i + 1 < i + 1)), operatorFieldComposition_zero_left, add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < i + 1)]]
      rw [Finset.sum_range_succ' (fun k =>
        ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
          (covGrad (I := I) (M := M) g (b + k) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
          (iteratedCovGrad g a b k W)) i]
      rw [operatorFieldApplicationLeibnizPsi_succ_zero]
      abel


theorem iteratedCovGrad_operatorFieldApply_eq (g : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) :
    iteratedCovGrad (I := I) g 0 s i (operatorFieldApply (I := I) (M := M) g b s Φ W) =
      ∑ k ∈ Finset.range (i + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 (b + k) (s + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i k)
          (iteratedCovGrad (I := I) g 0 b k W) := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b s Φ W]
  exact iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 b s Φ W i

/-- A parallel outer operator acts on the original slots of each covariant derivative. -/
theorem iteratedCovGrad_operatorFieldComposition_parallel_left
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (hΦ : covGrad g b c Φ = 0) (W : SmoothCcTensor g a b) (i : ℕ) :
    iteratedCovGrad g a c i (ccOperatorFieldComp g a b c Φ W) =
      ccOperatorFieldComp g a (b + i) (c + i)
        (slotExtendIter g b c i Φ) (iteratedCovGrad g a b i W) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedCovGrad_succ, ih, covGrad_operatorFieldComposition_eq,
      slotExtendIter_parallel g b c Φ hΦ, operatorFieldComposition_zero_left, zero_add]
    rfl

/-- A parallel inner operator is unchanged by differentiation of the composition. -/
theorem iteratedCovGrad_operatorFieldComposition_parallel_right
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b)
    (hW : covGrad g a b W = 0) (i : ℕ) :
    iteratedCovGrad g a c i (ccOperatorFieldComp g a b c Φ W) =
      ccOperatorFieldComp g a b (c + i) (iteratedCovGrad g b c i Φ) W := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedCovGrad_succ, ih, covGrad_operatorFieldComposition_eq,
      hW, operatorFieldComposition_zero_right, add_zero]
    rfl

end Spectral
end Analysis
end DifferentialGeometry

end
