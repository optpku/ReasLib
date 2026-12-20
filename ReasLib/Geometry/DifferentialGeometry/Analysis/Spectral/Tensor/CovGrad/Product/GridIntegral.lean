/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.JetBounds
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! # Bounds for the integral of all products in a derivative grid -/

noncomputable section

open Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A Sobolev bound at the base point controls the whole derivative grid.
The highest derivative appears quadratically, even beyond the prescribed L² bounds. -/
theorem grid_integral_tame
    (g : SmoothRiemannianMetric I M) (r s a : ℕ)
    (ha : 2 * (2 * (Module.finrank ℝ E / 2 + 1)) ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g r s),
        (∀ j : ℕ, j ≤ a → ‖iteratedCovGrad g r s j T‖ ≤ R) →
        ∀ i : ℕ,
          Integrable
            (fun x => ∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∏ m : Fin n, riemannianFiberNormSq g r (s + e m) x
                  ((iteratedCovGrad g r s (e m) T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, ∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∏ m : Fin n, riemannianFiberNormSq g r (s + e m) x
                  ((iteratedCovGrad g r s (e m) T).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K i * (1 + ‖iteratedCovGrad g r s i T‖ ^ 2) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨D, hD, hsup⟩ := exists_fiberNormSq_iteratedCovGrad_le_of_l2_bounds g r s 0 a ha
  let Λ := D * R
  have hΛ : 0 ≤ Λ := mul_nonneg hD hR
  let C := fun i : ℕ => if h : 1 ≤ i then
    (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
      g r s i h).choose else 0
  let w := fun i n : ℕ => max (C i) 1 ^ n * Λ ^ (2 * (n - 1))
  have hw (i n : ℕ) : 0 ≤ w i n :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) (pow_nonneg hΛ _)
  let K := fun i : ℕ => ∑ n ∈ Finset.range (i + 1), ∑ _e ∈ Finset.Nat.antidiagonalTuple n i, w i n
  have hK (i : ℕ) : 0 ≤ K i :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun _ _ => hw i n
  let V := ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨fun i => K i + V, fun i => add_nonneg (hK i) hV, fun T hT i => ?_⟩
  by_cases hi : i = 0
  · subst i
    simp only [Nat.zero_add, Finset.sum_range_one, Finset.Nat.antidiagonalTuple_zero_zero,
      Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    exact (le_add_of_nonneg_left (hK 0)).trans
      (le_mul_of_one_le_right (add_nonneg (hK 0) hV) (le_add_of_nonneg_right (sq_nonneg _)))
  have hi1 := Nat.one_le_iff_ne_zero.mpr hi
  have hΛsup : ∀ x : M, riemannianFiberNormSq g r s x (T.toSection x) ≤ Λ ^ 2 := by
    simpa only [iteratedCovGrad_zero, Nat.add_zero] using hsup T hR hT 0 le_rfl
  have hGN := (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
    g r s i hi1).choose_spec
  have hC : 0 ≤ C i := by simpa only [C, dite_eq_left hi1] using hGN.1
  let F := fun (n : ℕ) (e : Fin n → ℕ) (x : M) =>
    ∏ m : Fin n, riemannianFiberNormSq g r (s + e m) x
      ((iteratedCovGrad g r s (e m) T).toSection x)
  have hcell (n : ℕ) (e : Fin n → ℕ) (he : e ∈ Finset.Nat.antidiagonalTuple n i) :
      Integrable (F n e) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        (∫ x, F n e x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          w i n * ‖iteratedCovGrad g r s i T‖ ^ 2 := by
    refine grid_prod_int_le_interpolation g T (norm_nonneg _) i hi1 hΛ hΛsup le_rfl hC
      (fun j hj hji => ?_) n e (Finset.Nat.mem_antidiagonalTuple.mp he)
    simpa only [C, dite_eq_left hi1, SmoothCcTensor.norm_def] using hGN.2 T Λ hΛ hΛsup j hj hji
  have hint (n : ℕ) : Integrable
      (fun x => ∑ e ∈ Finset.Nat.antidiagonalTuple n i, F n e x) (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_finsetSum _ fun e he => (hcell n e he).1
  refine ⟨integrable_finsetSum _ fun n _ => hint n, ?_⟩
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right hV) (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg _) (add_nonneg (hK i) hV))
  unfold K
  rw [integral_finsetSum _ (fun n _ => hint n), Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [integral_finsetSum _ (fun e he => (hcell n e he).1), Finset.sum_mul]
  exact Finset.sum_le_sum fun e he => (hcell n e he).2

/-- A single family of bounds works in every subrange of the available
derivative orders, including the two highest orders. -/
theorem grid_integral_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {b : ℕ} (hb : b ≤ a + 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ b →
          MeasureTheory.Integrable
              (fun x => ∑ n ∈ Finset.range (i + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
              (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
            (∫ x, ∑ n ∈ Finset.range (i + 1),
                  ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                    ∏ m : Fin n,
                      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K i := by
  obtain ⟨K, hK, h⟩ := grid_integral_tame g₀ 0 2 (a + 2) (by omega) hR
  refine ⟨fun i => K i * (1 + R ^ 2), fun i => mul_nonneg (hK i) (by positivity),
    fun P hP i hi => ?_⟩
  obtain ⟨hint, hbound⟩ := h P hP i
  exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hP i (hi.trans hb)) 2)) (hK i))⟩

end DifferentialGeometry.Integral.Connection
