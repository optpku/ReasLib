/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Norm

/-! # Pointwise bounds from finite covariant jets

A single derivative is estimated by the sum of the L² norms. Squaring and summing gives
control of every derivative through an arbitrary order, uniformly in the base point.
-/

noncomputable section

open Manifold DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem exists_iteratedCovGrad_fiberNormSq_le_l2Jet_sum
    (g : SmoothRiemannianMetric I M) (r s q n : ℕ)
    (hn : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + q) ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g r s) (x : M),
      riemannianFiberNormSq g r (s + q) x ((iteratedCovGrad g r s q T).toSection x) ≤
        (C * ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g r s j T‖) ^ 2 := by
  let k := Module.finrank ℝ E / 2 + 1
  obtain ⟨A, hA, hEmb⟩ := tensorPouSobolevHilbert_embedding_Ck_gNorm g r (s + q) k 0
    (by unfold k; omega)
  obtain ⟨B, hB, hDer⟩ := iteratedCovGrad_toHs_norm_le g r s q (2 * k)
  obtain ⟨D, hD, hRev⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g r s (2 * k + q)
  refine ⟨A * B * D, by positivity, fun T x => ?_⟩
  have hsum : (∑ j ∈ Finset.range (2 * (2 * k + q) + 1),
      tensorL2Norm g r (s + j) (iteratedCovGrad g r s j T).toFun) ≤
      ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g r s j T‖ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ =>
      (SmoothCcTensor.norm_def (iteratedCovGrad g r s j T)).symm)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
      (fun _ _ _ => norm_nonneg _)
  rw [← riemannianFiberNorm_sq]
  refine pow_le_pow_left₀ (riemannianFiberNorm_nonneg _ _ _ _ _) ?_ 2
  rw [mul_assoc (A * B), mul_assoc A]
  exact (hEmb (iteratedCovGrad g r s q T) x).trans <|
    mul_le_mul_of_nonneg_left ((hDer T).trans <|
      mul_le_mul_of_nonneg_left ((hRev T).trans <|
        mul_le_mul_of_nonneg_left hsum hD) hB) hA.le

theorem exists_sum_fiberNormSq_iteratedCovGrad_le_l2Jet_sq
    (g : SmoothRiemannianMetric I M) (r s m n : ℕ)
    (hn : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + m) ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g r s) (x : M),
      (∑ q ∈ Finset.range (m + 1),
        riemannianFiberNormSq g r (s + q) x ((iteratedCovGrad g r s q T).toSection x)) ≤
      C ^ 2 * ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g r s j T‖ ^ 2 := by
  have h : ∀ q : ℕ, ∃ D : ℝ, q ≤ m → ∀ (T : SmoothCcTensor g r s) (x : M),
      riemannianFiberNormSq g r (s + q) x ((iteratedCovGrad g r s q T).toSection x) ≤
        (D * ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g r s j T‖) ^ 2 := by
    intro q
    by_cases hq : q ≤ m
    · obtain ⟨D, _, hD⟩ := exists_iteratedCovGrad_fiberNormSq_le_l2Jet_sum g r s q n (by omega)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun hqm => (hq hqm).elim⟩
  choose D hD using h
  let A := ∑ q ∈ Finset.range (m + 1), D q ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt (A * ((n + 1 : ℕ) : ℝ)), Real.sqrt_nonneg _, fun T x => ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_assoc]
  refine le_trans (Finset.sum_le_sum fun q hq => hD q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) T x) ?_
  simp_rw [mul_pow]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hA
  simpa only [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
    (f := fun j => ‖iteratedCovGrad g r s j T‖)

theorem exists_fiberNormSq_iteratedCovGrad_le_of_l2_bounds
    (g : SmoothRiemannianMetric I M) (r s m n : ℕ)
    (hn : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + m) ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g r s) {R : ℝ}, 0 ≤ R →
      (∀ j : ℕ, j ≤ n → ‖iteratedCovGrad g r s j T‖ ≤ R) →
      ∀ q : ℕ, q ≤ m → ∀ x : M,
        riemannianFiberNormSq g r (s + q) x ((iteratedCovGrad g r s q T).toSection x) ≤ (C * R) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_sum_fiberNormSq_iteratedCovGrad_le_l2Jet_sq g r s m n hn
  refine ⟨C * Real.sqrt ((n + 1 : ℕ) : ℝ), by positivity, fun T R _ hT q hq x => ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  refine le_trans (Finset.single_le_sum
    (f := fun i => riemannianFiberNormSq g r (s + i) x ((iteratedCovGrad g r s i T).toSection x))
    (fun _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)))
    ((h T x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (n + 1)) fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hT j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2

end DifferentialGeometry.Analysis.Sobolev

end
