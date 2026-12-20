/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Grid.H3Integral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Composition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.TameEnvelope
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.BackgroundDifferences
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.OperatorDecompositions
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TraceDiagonalGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.TensorSymmetrizationNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The same spectral bound controls every covariant jet along a metric segment. -/
theorem exists_covariantJetNormSq_convexPerturbation_le
    (g₀ : SmoothRiemannianMetric I M) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T T' : SmoothCcTensor g₀ 0 2) (R : ℝ), 0 ≤ R →
      ‖ccTensorToHs g₀ 2 (m : ℝ) T‖ ≤ R →
      ‖ccTensorToHs g₀ 2 (m : ℝ) T'‖ ≤ R →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, covariantJetNormSq g₀ m
        (convexPerturbation g₀ T T' s) ≤ (C * R) ^ 2 := by
  obtain ⟨C, hC, hjet⟩ := hsJet_le g₀ 2 m
  refine ⟨C, hC, ?_⟩
  intro T T' R _ hT hT' s hs
  have hpath : ‖ccTensorToHs g₀ 2 (m : ℝ) (convexPerturbation g₀ T T' s)‖ ≤ R := by
    rw [show convexPerturbation g₀ T T' s = (1 - s) • T' + s • T from rfl,
      ccTensorToHs_add, ccTensorToHs_smul, ccTensorToHs_smul]
    refine (norm_add_le _ _).trans ?_
    have h₁ := sub_nonneg.mpr hs.2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h₁, abs_of_nonneg hs.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hT' h₁)
      (mul_le_mul_of_nonneg_left hT hs.1)).trans_eq (by ring)
  unfold covariantJetNormSq
  exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((hjet _).trans (mul_le_mul_of_nonneg_left hpath hC)) 2)

def lowJetGrid (g : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2) (k : ℕ) (x : M) : ℝ :=
  ∑ n ∈ Finset.range (k + 1),
    ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
      ∏ m : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x)

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem grid_h1_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 3),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi2 : i < 2 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 3),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 3),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi2)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h1_of_grid
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 3), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h1_le (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem grid_h2_low
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 3 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 1),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 1), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi3 : i < 3 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 1),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 1),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 1),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi3)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_of_grid_low
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 1),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h2_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 1), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h2_low (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem grid_h2_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 3 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 2),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi3 : i < 3 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 2),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 2),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 2),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi3)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_of_grid
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 2),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 2), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h2_le (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_grid_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 2),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨K0, hK0, hgrid0⟩ := h2_grid_int (I := I) (M := M) hDim g
  obtain ⟨K3, hK3, hgrid3⟩ := h3_top_grid_int (I := I) (M := M) hDim g
  let L : ℝ → ℕ → ℝ := fun R i =>
    ∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i =>
    ∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R =>
    ∑ i ∈ Finset.range 3, C i * L R i
  let Q1 : ℝ → ℝ := fun R =>
    ∑ i ∈ Finset.range 3, C i * T R i
  let B0 : ℝ → ℝ := fun R => Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (Q1 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ => by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact le_rfl
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ => by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp only [ite_eq_right hk]
        exact le_rfl
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ => Real.sqrt_nonneg _,
    fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ R A hR hA hP2 htop hΦ
  let Km : ℕ → ℝ := fun k => if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, Nat.reduceAdd] using
        hgrid3 P R A hR hA hP2 htop
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3] using
        hgrid0 P R hR hP2 k hk2
  have hle := grid_h2_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 2), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      ring
    · simp only [Km, ite_eq_right hk]
      ring
  have hQeq :
      (∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hsplit i]
            ring
      _ = (∑ i ∈ Finset.range 3, C i * L R i) +
          ∑ i ∈ Finset.range 3, (C i * T R i) * A ^ 2 := by
            rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
            simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

theorem trace_h2
    (p : ℕ) (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin (p + 2))) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ (p + 2) p i
            (reindexedPureTrace g₀ g₁ p σ)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    lieCorrectionZeroTr_pointwise_antidiagonalGrid_le (I := I) (M := M) p g₀ hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_of_grid_low (I := I) (M := M)
    (r := p + 2) (s := p) hDim g₀ C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound σ A hA hP
  refine hB P (reindexedPureTrace g₀ g₁ p σ) A hA hP ?_
  intro i hi x
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound σ i x

theorem connLow_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_of_grid (I := I) (M := M)
    (r := 0) (s := 3) hDim g₀ C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  refine hB P (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) A hA hP ?_
  intro i hi x
  rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound i x

theorem connLow_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨B0, B1, hB0, hB1, hB⟩ := h2_grid_tame (I := I) (M := M)
    (r := 0) (s := 3) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hsingle : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact (Finset.single_le_sum
      (f := fun j : ℕ => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem).trans hP3
  have htop : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A := by
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 3 P)]
  refine hB P (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) R A hR hA hP2 htop ?_
  intro i hi x
  rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound i x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem symm_grad3_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    ccTensor02SymmCovGrad3 (I := I) (M := M) g (T - U) =
      ccTensor02SymmCovGrad3 (I := I) (M := M) g T -
        ccTensor02SymmCovGrad3 (I := I) (M := M) g U := by
  rw [ccTensor02SymmCovGrad3_def, ccTensor02SymmCovGrad3_def, ccTensor02SymmCovGrad3_def,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensor02Symm_sub,
    DifferentialGeometry.Analysis.Spectral.covGrad_sub]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem koszul_covec_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    koszulCovecCc (I := I) g (T - U) =
      koszulCovecCc (I := I) g T - koszulCovecCc (I := I) g U := by
  unfold koszulCovecCc
  rw [symm_grad3_sub g T U]
  rw [domDomCongrSection_sub, domDomCongrSection_sub,
    domDomCongrSection_sub]
  module

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_sub_le
    (g gT gU : SmoothRiemannianMetric I M) {m : ℕ} (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v = g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v = g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq g m (metricConnectionDifferenceLoweredCoefficient g gT g - metricConnectionDifferenceLoweredCoefficient g gU g) ≤
      covariantJetNormSq g (m + 1) (T - U) := by
  rw [metricConnectionDifferenceLoweredCoefficient_self_eq_koszulCovecCc g gT T hTtie,
    metricConnectionDifferenceLoweredCoefficient_self_eq_koszulCovecCc g gU U hUtie,
    ← domDomCongrSection_sub, ← koszul_covec_sub g T U,
    covariantJetNormSq_domDomCongrSection]
  exact covariantJetNormSq_koszulCovecCc_le g m (T - U)

omit [NeZero (Module.finrank ℝ E)] in
theorem pbLow_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 1 1 2
  let SF : ℝ := ∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g₀ 1 2 j
      (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun j _ => sq_nonneg _
  let AF : ℝ := Real.sqrt SF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hAFsq : SF = AF ^ 2 := by
    simp only [AF, Real.sq_sqrt hSF]
  let B : ℝ → ℝ := fun A => C * AF * A
  refine ⟨B, fun A hA => mul_nonneg (mul_nonneg hC hAF) hA, ?_⟩
  intro P A hA hP
  let W : SmoothCcTensor g₀ 1 1 :=
    cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
      (ccTensor02Symm (I := I) (M := M) g₀ P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    intro j hj
    have hraise :
        ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 =
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (ccTensor02Symm (I := I) (M := M) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [W] using
          (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P) j x))
    rw [hraise]
    have hs := norm_iteratedCovGrad_tensorSymmetrization_le
      (I := I) (M := M) g₀ P j
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j
      (ccTensor02Symm (I := I) (M := M) g₀ P)),
      norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j P)]
  have hW : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum hWterm).trans hP
  have hout := hprod (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) W AF A
    hAF hA (by simpa only [SF] using hAFsq.le) hW
  have heq : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i
        (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) =
      ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 1 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
            (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) W)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [W] using
      normSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) (fun _ => rfl) i
  rw [heq]
  simpa only [B] using hout

omit [NeZero (Module.finrank ℝ E)] in
theorem pbLow_h2_mul
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) ≤
          (C * A) ^ 2 := by
  classical
  obtain ⟨Ca, hCa, hprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 1 1 2
  let SF : ℝ := ∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g₀ 1 2 j
      (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let AF : ℝ := Real.sqrt SF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hAFsq : SF = AF ^ 2 := by
    simp only [AF, Real.sq_sqrt hSF]
  let C : ℝ := Ca * AF
  refine ⟨C, mul_nonneg hCa hAF, ?_⟩
  intro P A hA hP
  let W : SmoothCcTensor g₀ 1 1 :=
    cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
      (ccTensor02Symm (I := I) (M := M) g₀ P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    intro j _hj
    have hraise :
        ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 =
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (ccTensor02Symm (I := I) (M := M) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [W] using
          (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P) j x))
    rw [hraise]
    have hs := norm_iteratedCovGrad_tensorSymmetrization_le
      (I := I) (M := M) g₀ P j
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j
      (ccTensor02Symm (I := I) (M := M) g₀ P)),
      norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j P)]
  have hW : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2) ≤ A ^ 2 :=
    (Finset.sum_le_sum hWterm).trans hP
  have hout := hprod (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) W AF A
    hAF hA (by simpa only [SF] using hAFsq.le) hW
  have heq : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i
        (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) =
      ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 1 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
            (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) W)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    simpa only [W] using
      normSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gB
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) (fun _ => rfl) i
  rw [heq]
  simpa only [C] using hout

omit [NeZero (Module.finrank ℝ E)] in
/-- Both H¹ and H² estimates follow from the fixed H² multiplier. The
coefficient of the highest derivative of the perturbation is one. -/
theorem exists_metricConnectionDifferenceLoweredCoefficient_jet_le
    (hDim : Module.finrank ℝ E = 3) (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (x : M) (v w : TangentSpace I x),
          g₁.inner x v w = g₀.inner x v w + ccTensorBilinSymm g₀ P x v w)
        (m : ℕ), m ≤ 2 → ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq g₀ 2 P ≤ R ^ 2 →
        covariantJetNormSq g₀ (m + 1) P ≤ A ^ 2 →
        covariantJetNormSq g₀ m (metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB) ≤
          (A + B R) ^ 2 := by
  obtain ⟨BP, hBP, hp⟩ := pbLow_h2 hDim g₀ gB
  let D := metricLoweredConnectionDifferenceCoefficient g₀ gB
  let F := Real.sqrt (covariantJetNormSq g₀ 2 D)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  refine ⟨fun R => F + BP R, fun R hR => add_nonneg hF (hBP R hR), ?_⟩
  intro g₁ P htie m hm R A hR hA hP hA'
  have hD : covariantJetNormSq g₀ m D ≤ F ^ 2 := by
    rw [show F ^ 2 = _ from Real.sq_sqrt (covariantJetNormSq_nonneg g₀ (m := 2) D)]
    exact covariantJetNormSq_mono g₀ hm D
  simpa only [add_assoc] using
    covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_le_sq
      g₀ g₁ gB m P htie hA hF (hBP R hR) hA' hD
      ((covariantJetNormSq_mono g₀ hm _).trans (hp P R hR hP))

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem deTurckLieLowerOrderTail_split
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
        lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀) +
        (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg +
          deTurckLieEndoTermField (I := I) (M := M) g₀ g₁ g₀) := by
  rw [endomorphismTermField_eq_deTurckLieCovariantDerivativeInsertionCoeffField (I := I) (M := M) g₀ g₁ g₀]
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem deTurckLieLowerOrderTail_decomposition
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
        lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀) +
        ((((lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g_bg -
              lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀) +
            lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁) +
          lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g_bg) +
        lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁) := by
  rw [deTurckLieLowerOrderTail_split (I := I) (M := M) g₀ g₁ g_bg,
    tail_base_split (I := I) (M := M) g₀ g₁ g_bg]

omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckLieLowerOrderTail_h1_bound_of_component_bounds
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (Bd Bi Bv Ba Br : ℝ)
    (hD : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField g₀ g₁ g₀)‖ ^ 2) ≤ Bd ^ 2)
    (hI : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (lieCorrectionZeroInsertion g₀ g₁ g_bg -
          lieCorrectionZeroInsertion g₀ g₁ g₀)‖ ^ 2) ≤ Bi ^ 2)
    (hV : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (lieCorrectionZeroVectorBundle g₀ g₁)‖ ^ 2) ≤ Bv ^ 2)
    (hA : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (lieCorrectionZeroMixedConnection g₀ g₁ g_bg)‖ ^ 2) ≤ Ba ^ 2)
    (hR : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (lieCorrectionZeroRiemann g₀ g₁)‖ ^ 2) ≤ Br ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField g₀ g₁ g_bg +
          lieCorrectionZeroField g₀ g₁ g_bg)‖ ^ 2) ≤
      (|Bd| + |Bi| + |Bv| + |Ba| + |Br|) ^ 2 := by
  let Df : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField g₀ g₁ g_bg -
      deTurckLieCovariantDerivativeInsertionField g₀ g₁ g₀
  let Ins : SmoothCcTensor g₀ 2 2 :=
    lieCorrectionZeroInsertion g₀ g₁ g_bg -
      lieCorrectionZeroInsertion g₀ g₁ g₀
  let VB : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroVectorBundle g₀ g₁
  let AM : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroMixedConnection g₀ g₁ g_bg
  let RF : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroRiemann g₀ g₁
  let V : Fin 5 → SmoothCcTensor g₀ 2 2 := ![Df, Ins, VB, AM, RF]
  let b : Fin 5 → ℝ := ![Bd, Bi, Bv, Ba, Br]
  have h (i : Fin 5) : covariantJetNormSq g₀ 1 (V i) ≤ |b i| ^ 2 := by
    rw [sq_abs]
    fin_cases i
    · exact hD
    · exact hI
    · exact hV
    · exact hA
    · exact hR
  rw [deTurckLieLowerOrderTail_decomposition]
  simpa [V, b, Fin.sum_univ_succ, add_assoc, covariantJetNormSq, Df, Ins, VB, AM, RF] using
    covariantJetNormSq_sum_le_sq g₀ 1 Finset.univ V (fun i => |b i|)
      (fun i _ => abs_nonneg _) (fun i _ => h i)

theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_component_bounds
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ δ' : ℝ}
    (hδ : gFibreOpBound g₀
      (ccTensorBilinSymm g₀ T) δ)
    (hδ' : gFibreOpBound g₀
      (ccTensorBilinSymm g₀ T') δ')
    (s Br Bd Bt : ℝ)
    (hRic : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField g₀
          (metricPerturbationPath g₀ T T' hδ hδ' s))‖ ^ 2) ≤ Br ^ 2)
    (hDLa : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField g₀
          (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Bd ^ 2)
    (hTail : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField g₀
            (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg +
          lieCorrectionZeroField g₀
            (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Bt ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad g₀ 2 2 i
        (ricciDeTurckRemainderZeroOrderCoefficient g₀ g_bg T T' hδ hδ' s)‖ ^ 2) ≤
      (2 * |Br| + |Bd| + |Bt|) ^ 2 := by
  let Ric : SmoothCcTensor g₀ 2 2 :=
    linearizedRicciConnectionDifferenceOrder0CoeffField g₀
      (metricPerturbationPath g₀ T T' hδ hδ' s)
  let DLa : SmoothCcTensor g₀ 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField g₀
      (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg
  let Tail : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField g₀
        (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg +
      lieCorrectionZeroField g₀
        (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg
  have hrhs : ricciDeTurckRemainderZeroOrderCoefficient g₀ g_bg T T' hδ hδ' s =
      (-2 : ℝ) • Ric + (DLa + Tail) := by
    simp only [ricciDeTurckRemainderZeroOrderCoefficient, linearizedRicciConnectionDifferenceOrder0Coeff,
      Ric, DLa, Tail]
    rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField]
    abel
  rw [hrhs]
  have hR : covariantJetNormSq g₀ 1 ((-2 : ℝ) • Ric) ≤ (2 * |Br|) ^ 2 := by
    rw [covariantJetNormSq_smul, mul_pow, sq_abs, neg_sq]
    exact mul_le_mul_of_nonneg_left hRic (sq_nonneg _)
  have hD : covariantJetNormSq g₀ 1 DLa ≤ |Bd| ^ 2 := by rw [sq_abs]; exact hDLa
  have hT : covariantJetNormSq g₀ 1 Tail ≤ |Bt| ^ 2 := by rw [sq_abs]; exact hTail
  rw [add_assoc]
  exact covariantJetNormSq_add_le_sq g₀ (by positivity) (by positivity) hR
    (covariantJetNormSq_add_le_sq g₀ (abs_nonneg _) (abs_nonneg _) hD hT)

omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_one_coefficient_sobolev_two_bound
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm g₀ T') δ')
    (s : ℝ) (Ar Al : ℝ)
    (hRic : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1CoeffField g₀
          (metricPerturbationPath g₀ T T' hδ hδ' s))‖ ^ 2) ≤ Ar ^ 2)
    (hLie : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad g₀ 3 2 i
        (deTurckLieFirstOrderCoeff g₀
          (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Al ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad g₀ 3 2 i
        (ricciDeTurckRemainderFirstOrderCoefficient g₀ g_bg T T' hδ hδ' s)‖ ^ 2) ≤
      (Real.sqrt (2 * (4 * Ar ^ 2 + Al ^ 2))) ^ 2 := by
  let gm := metricPerturbationPath g₀ T T' hδ hδ' s
  let X := linearizedRicciConnectionDifferenceOrder1CoeffField g₀ gm
  let Y := deTurckLieFirstOrderCoeff g₀ gm g_bg
  have h := covariantJetNormSq_add_le g₀ 2 ((-2 : ℝ) • X) Y
  rw [covariantJetNormSq_smul, neg_sq] at h
  have hRic' : covariantJetNormSq g₀ 2 X ≤ Ar ^ 2 := hRic
  have hLie' : covariantJetNormSq g₀ 2 Y ≤ Al ^ 2 := hLie
  have hout := h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hRic' (sq_nonneg _)) hLie') (by norm_num))
  rw [Real.sq_sqrt (by positivity)]
  simpa only [ricciDeTurckRemainderFirstOrderCoefficient, linearizedRicciConnectionDifferenceOrder1Coeff,
    covariantJetNormSq, X, Y, gm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hout

end DifferentialGeometry.PDE.RicciFlow

end
