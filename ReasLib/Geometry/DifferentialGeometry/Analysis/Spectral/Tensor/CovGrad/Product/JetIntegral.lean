/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiniteProductHolder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Integral
namespace Connection

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- An exact interpolation estimate for a product of squared derivative
norms. The total derivative order is `i`. The list can have arbitrary length
and may include zero orders. -/
theorem grid_prod_int_le_interpolation
    (g₀ : SmoothRiemannianMetric I M) {r s : ℕ}
    (P : SmoothCcTensor g₀ r s)
    {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) (hi1 : 1 ≤ i)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ)
    (hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (P.toSection x) ≤ Λ ^ 2)
    (hNi : ‖iteratedCovGrad (I := I) g₀ r s i P‖ ≤ R)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hGNP : ∀ j : ℕ, 0 < j → j < i →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
              ((iteratedCovGrad (I := I) g₀ r s j P).toSection x)) ^ ((i : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
        C * Λ ^ (2 * (1 - (j : ℝ) / (i : ℝ))) * R ^ (2 * (j : ℝ) / (i : ℝ)))
    (n : ℕ) (e : Fin n → ℕ) (he : ∑ m, e m = i) :
    MeasureTheory.Integrable
        (fun x => ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
            ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
              ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (max C 1) ^ n * Λ ^ (2 * (n - 1)) * R ^ 2 := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  let F (j : ℕ) (x : M) := riemannianFiberNormSq g₀ r (s + j) x
    ((iteratedCovGrad g₀ r s j P).toSection x)
  have hF (j : ℕ) : Continuous (F j) :=
    (iteratedCovGrad g₀ r s j P).continuous_riemannianFiberNormSq
  refine ⟨(continuous_finsetProd Finset.univ fun m _ => hF (e m)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  let θ (m : Fin n) := (e m : ℝ) / i
  have hi : (0 : ℝ) < i := by exact_mod_cast hi1
  have hθ (m) (_ : m ∈ Finset.univ) : 0 ≤ θ m := div_nonneg (Nat.cast_nonneg _) hi.le
  have hθs : ∑ m, θ m = 1 := by
    simp only [θ, ← Finset.sum_div, ← Nat.cast_sum, he, div_self hi.ne']
  let B (m : Fin n) := max C 1 * Λ ^ (2 * (1 - θ m)) * R ^ (2 * θ m)
  have hB : (∏ m, B m) = (max C 1) ^ n * Λ ^ (2 * (n - 1)) * R ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      MeasureTheory.Holder.prod_interpolation _ hθ hθs hΛ_nn hR (max C 1)
  have hone : 1 ≤ max C 1 := le_max_right _ _
  let μ := riemannianVolumeMeasure I M g₀
  let N (m : Fin n) := (∫ x, F (e m) x ^ ((i : ℝ) / (e m : ℝ)) ∂μ) ^ θ m
  have hpos (m : Fin n) (hm : 0 < e m) : N m ≤ B m := by
    have hle : e m ≤ i := (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ m)).trans_eq he
    rcases hle.eq_or_lt with h | h
    · have htop : (∫ x, F i x ∂μ) = ‖iteratedCovGrad g₀ r s i P‖ ^ 2 :=
        (norm_sq_eq_integral_riemannianFiberNormSq _).symm
      simp only [N, B, θ, h, div_self hi.ne', Real.rpow_one, htop, sub_self, mul_zero,
        Real.rpow_zero, mul_one, Real.rpow_two]
      exact (pow_le_pow_left₀ (norm_nonneg _) hNi 2).trans (le_mul_of_one_le_left (sq_nonneg _) hone)
    · refine (hGNP _ hm h).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hΛ_nn _))
          (Real.rpow_nonneg hR _)
  refine (holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound
    g₀ Finset.univ (fun _ => r) (fun m => s + e m) (fun m => iteratedCovGrad g₀ r s (e m) P)
    e i hi1 he (fun _ => Λ ^ 2) (fun _ _ _ => sq_nonneg _)
    (fun m _ hm x => by rw [hm]; exact hΛsup x)).trans ?_
  rw [← hB, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (fun m => e m = 0)]
  simp only [← Nat.pos_iff_ne_zero]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_)
    (Finset.prod_le_prod₀ ?_ ?_) ?_ ?_
  · intro m hm
    simp only [B, θ, (Finset.mem_filter.mp hm).2, Nat.cast_zero, zero_div, sub_zero, mul_one,
      mul_zero, Real.rpow_zero, Real.rpow_two]
    exact le_mul_of_one_le_left (sq_nonneg _) hone
  · exact fun _ _ => Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (riemannianFiberNormSq_nonneg _ _ _ x _) _) _
  · exact fun m hm => hpos m (Finset.mem_filter.mp hm).2
  · exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (riemannianFiberNormSq_nonneg _ _ _ x _) _) _
  · exact Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (hC_nn.trans (le_max_left C 1))
      (Real.rpow_nonneg hΛ_nn _)) (Real.rpow_nonneg hR _)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem grid_prod_int_le
    (g₀ : SmoothRiemannianMetric I M) {r s : ℕ}
    (P : SmoothCcTensor g₀ r s)
    {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) (hi1 : 1 ≤ i)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ)
    (hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (P.toSection x) ≤ Λ ^ 2)
    (hNi : ‖iteratedCovGrad (I := I) g₀ r s i P‖ ≤ R)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hGNP : ∀ j : ℕ, 0 < j → j < i →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
              ((iteratedCovGrad (I := I) g₀ r s j P).toSection x)) ^ ((i : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
        C * Λ ^ (2 * (1 - (j : ℝ) / (i : ℝ))) * R ^ (2 * (j : ℝ) / (i : ℝ)))
    (n : ℕ) (hn_le : n ≤ i) (e : Fin n → ℕ) (he : ∑ m, e m = i) :
    MeasureTheory.Integrable
        (fun x => ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
            ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
              ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (i : ℝ) * (max Λ (max C 1)) ^ (7 * i) * R ^ 2 := by
  obtain ⟨hint, hb⟩ := grid_prod_int_le_interpolation g₀ P hR i hi1 hΛ_nn hΛsup hNi hC_nn hGNP n e he
  refine ⟨hint, hb.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  let A := max Λ (max C 1)
  have hA : 1 ≤ A := (le_max_right C 1).trans (le_max_right _ _)
  have hB : 0 ≤ max C 1 := hC_nn.trans (le_max_left _ _)
  calc
    _ ≤ A ^ n * A ^ (2 * (n - 1)) :=
      mul_le_mul (pow_le_pow_left₀ hB (le_max_right _ _) _)
        (pow_le_pow_left₀ hΛ_nn (le_max_left _ _) _) (pow_nonneg hΛ_nn _) (pow_nonneg (zero_le_one.trans hA) _)
    _ ≤ A ^ (7 * i) := by rw [← pow_add]; exact pow_le_pow_right₀ hA (by omega)
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hA) _) (by exact_mod_cast hi1)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- A uniform bound for terms of a derivative grid up to order `i`.
Zero derivative orders are allowed. -/
theorem grid_prod_int_le_max
    (g₀ : SmoothRiemannianMetric I M) {r s : ℕ}
    (P : SmoothCcTensor g₀ r s)
    {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) (hi1 : 1 ≤ i)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ)
    (hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (P.toSection x) ≤ Λ ^ 2)
    (hNi : ‖iteratedCovGrad (I := I) g₀ r s i P‖ ≤ R)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hGNP : ∀ j : ℕ, 0 < j → j < i →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
              ((iteratedCovGrad (I := I) g₀ r s j P).toSection x)) ^ ((i : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
        C * Λ ^ (2 * (1 - (j : ℝ) / (i : ℝ))) * R ^ (2 * (j : ℝ) / (i : ℝ)))
    (n : ℕ) (hn_le : n ≤ i) (e : Fin n → ℕ) (he : ∑ m, e m = i) :
    MeasureTheory.Integrable
        (fun x => ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
            ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ r (s + e m) x
              ((iteratedCovGrad (I := I) g₀ r s (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (max Λ (max R (max C 1))) ^ (3 * i) := by
  obtain ⟨hint, hb⟩ := grid_prod_int_le_interpolation g₀ P hR i hi1 hΛ_nn hΛsup hNi hC_nn hGNP n e he
  refine ⟨hint, hb.trans ?_⟩
  let A := max Λ (max R (max C 1))
  have hC : max C 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 1 ≤ A := (le_max_right _ _).trans hC
  have hRA : R ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  calc
    _ ≤ A ^ n * A ^ (2 * (n - 1)) * A ^ 2 := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hC_nn.trans (le_max_left _ _)) hC _)
        (pow_le_pow_left₀ hΛ_nn (le_max_left _ _) _) (pow_nonneg hΛ_nn _)
        (pow_nonneg (zero_le_one.trans hA) _)) (pow_le_pow_left₀ hR hRA 2)
        (sq_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _)
          (pow_nonneg (zero_le_one.trans hA) _))
    _ ≤ _ := by rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hA (by omega)

end Connection
end Integral
end DifferentialGeometry
