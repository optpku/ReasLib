/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Normed.FiniteSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

noncomputable section

open Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable abbrev covariantJetNormSq
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S : SmoothCcTensor g r s) : ℝ :=
  ∑ q ∈ Finset.range (m + 1),
    ‖iteratedCovGrad (I := I) g r s q S‖ ^ 2

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem covariantJetNormSq_iteratedCovGrad_le (g : SmoothRiemannianMetric I M)
    {r s : ℕ} (q m : ℕ) (S : SmoothCcTensor g r s) :
    covariantJetNormSq g q (iteratedCovGrad g r s m S) ≤ covariantJetNormSq g (q + m) S :=
  sum_iteratedCovGrad_comp_le g q m S (fun _ V => ‖V‖ ^ 2) fun _ _ => sq_nonneg _

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- Sum estimates for the individual covariant derivatives up to the jet order. -/
theorem covariantJetNormSq_le_mul_of_norm_sq_le
    (g : SmoothRiemannianMetric I M) {a b a' b' : ℕ}
    (X : SmoothCcTensor g a b) (Y : SmoothCcTensor g a' b') {K : ℝ}
    (n : ℕ) (h : ∀ i ≤ n,
      ‖iteratedCovGrad g a b i X‖ ^ 2 ≤ K * ‖iteratedCovGrad g a' b' i Y‖ ^ 2) :
    covariantJetNormSq g n X ≤ K * covariantJetNormSq g n Y := by
  unfold covariantJetNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
theorem covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le
    (g : SmoothRiemannianMetric I M) {a b a' b' : ℕ}
    (X : SmoothCcTensor g a b) (Y : SmoothCcTensor g a' b') {K : ℝ}
    (h : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq g a (b + i) x
        ((iteratedCovGrad (I := I) g a b i X).toSection x) ≤
      K * riemannianFiberNormSq g a' (b' + i) x
        ((iteratedCovGrad (I := I) g a' b' i Y).toSection x))
    (n : ℕ) :
    covariantJetNormSq g n X ≤
      K * covariantJetNormSq g n Y := by
  exact covariantJetNormSq_le_mul_of_norm_sq_le g X Y n fun i _ =>
    norm_sq_le_of_riemannianFiberNormSq_le g _ _ (h i)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem covariantJetNormSq_nonneg
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (S : SmoothCcTensor g r s) :
    0 ≤ covariantJetNormSq (I := I) (M := M) g m S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (c • S) =
      c ^ 2 * covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- Uniform scalar bounds propagate through all orders of covariant derivatives. -/
theorem covariantJetNormSq_smul_le_of_abs_le
    {g : SmoothRiemannianMetric I M} {r s m : ℕ} {a A D : ℝ} {T : SmoothCcTensor g r s}
    (ha : |a| ≤ A) (hT : covariantJetNormSq g m T ≤ D) :
    covariantJetNormSq g m (a • T) ≤ A ^ 2 * D := by
  rw [covariantJetNormSq_smul, ← sq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hT
    (covariantJetNormSq_nonneg g T) (sq_nonneg _)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_smul_le
    {g : SmoothRiemannianMetric I M} {r s m : ℕ} {a D : ℝ} {T : SmoothCcTensor g r s}
    (ha : |a| ≤ 1) (hT : covariantJetNormSq g m T ≤ D) :
    covariantJetNormSq g m (a • T) ≤ D := by
  simpa only [one_pow, one_mul] using covariantJetNormSq_smul_le_of_abs_le ha hT

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_zero_section
    (g : SmoothRiemannianMetric I M) (r s m : ℕ) :
    iteratedCovGrad (I := I) g r s m
        (0 : SmoothCcTensor g r s) = 0 := by
  induction m with
  | zero => rw [iteratedCovGrad_zero]
  | succ m ih => rw [iteratedCovGrad_succ, ih, covGrad_zero]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    {ι : Type*} (u : Finset ι) (V : ι → SmoothCcTensor g r s) :
    iteratedCovGrad g r s m (∑ i ∈ u, V i) =
      ∑ i ∈ u, iteratedCovGrad g r s m (V i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iteratedCovGrad_zero_section]
  | @insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iteratedCovGrad_add, ih]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
/-- Cauchy–Schwarz for a finite sum of tensors at every derivative order.
The factor is the size of the family, independent of the jet order. -/
theorem covariantJetNormSq_sum_le_card_mul_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    {ι : Type*} (u : Finset ι) (V : ι → SmoothCcTensor g r s) :
    covariantJetNormSq g m (∑ i ∈ u, V i) ≤
      (u.card : ℝ) * ∑ i ∈ u, covariantJetNormSq g m (V i) := by
  unfold covariantJetNormSq
  simp_rw [iteratedCovGrad_sum]
  exact Finset.sum_norm_sum_sq_le_card_mul_sum _ u
    (fun i q => iteratedCovGrad g r s q (V i))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
/-- Individual bounds on the jets add with constant one. -/
theorem covariantJetNormSq_sum_le_sq
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    {ι : Type*} (u : Finset ι) (V : ι → SmoothCcTensor g r s) (b : ι → ℝ)
    (hb : ∀ i ∈ u, 0 ≤ b i)
    (hV : ∀ i ∈ u, covariantJetNormSq g m (V i) ≤ b i ^ 2) :
    covariantJetNormSq g m (∑ i ∈ u, V i) ≤ (∑ i ∈ u, b i) ^ 2 := by
  unfold covariantJetNormSq
  simp_rw [iteratedCovGrad_sum]
  exact Finset.sum_norm_sum_sq_le _ u (fun i q => iteratedCovGrad g r s q (V i)) b hb hV

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
theorem covariantJetNormSq_sum_le_card_sq
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    {ι : Type*} (u : Finset ι) (V : ι → SmoothCcTensor g r s) {K : ℝ}
    (h : ∀ i ∈ u, covariantJetNormSq g m (V i) ≤ K) :
    covariantJetNormSq g m (∑ i ∈ u, V i) ≤ (u.card : ℝ) ^ 2 * K := by
  refine (covariantJetNormSq_sum_le_card_mul_sum g m u V).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- Combine two upper bounds for the jet norm without a loss in the constant. -/
theorem covariantJetNormSq_add_le_sq
    (g : SmoothRiemannianMetric I M) {r s m : ℕ} {S V : SmoothCcTensor g r s}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : covariantJetNormSq g m S ≤ A ^ 2) (hV : covariantJetNormSq g m V ≤ B ^ 2) :
    covariantJetNormSq g m (S + V) ≤ (A + B) ^ 2 := by
  unfold covariantJetNormSq
  simp_rw [iteratedCovGrad_add]
  exact Finset.sum_norm_add_sq_le _ (fun i => iteratedCovGrad g r s i S)
    (fun i => iteratedCovGrad g r s i V) hA hB hS hV

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_add_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S V : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (S + V) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g m S +
        covariantJetNormSq (I := I) (M := M) g m V) := by
  simpa [Fin.sum_univ_succ] using
    covariantJetNormSq_sum_le_card_mul_sum g m Finset.univ ![S, V]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_neg
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (-S) =
      covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [iteratedCovGrad_neg, norm_neg]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
/-- Bound the jet of a difference with the same constants as the triangle inequality. -/
theorem covariantJetNormSq_sub_le_sq
    (g : SmoothRiemannianMetric I M) {r s m : ℕ} {S V : SmoothCcTensor g r s}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : covariantJetNormSq g m S ≤ A ^ 2) (hV : covariantJetNormSq g m V ≤ B ^ 2) :
    covariantJetNormSq g m (S - V) ≤ (A + B) ^ 2 := by
  rw [sub_eq_add_neg]
  exact covariantJetNormSq_add_le_sq g hA hB hS (by rwa [covariantJetNormSq_neg])

open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- A uniform bound and an L² gradient estimate control the first jet. -/
theorem covariantJetNormSq_one_le_of_fiberNorm
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (Φ : SmoothCcTensor g r s)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΦ : ∀ x : M, riemannianFiberNormSq g r s x (Φ.toSection x) ≤ A ^ 2)
    (hgrad : ‖covGrad g r s Φ‖ ≤ B) :
    covariantJetNormSq g 1 Φ ≤
      (A * Real.sqrt (riemannianVolumeMeasure I M g Set.univ).toReal + B) ^ 2 := by
  let v := (riemannianVolumeMeasure I M g Set.univ).toReal
  have h0 : ‖Φ‖ ^ 2 ≤ (A * Real.sqrt v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ v from ENNReal.toReal_nonneg)]
    exact norm_le_of_pointwise_fiberNormSq_bound_rs g r s Φ _ hΦ
  simp only [covariantJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_succ, iteratedCovGrad_zero]
  refine (add_le_add h0 (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)).trans ?_
  rw [add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem covariantJetNormSq_mono
    (g : SmoothRiemannianMetric I M) {r s m n : ℕ}
    (hmn : m ≤ n) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m S ≤
      covariantJetNormSq (I := I) (M := M) g n S := by
  unfold covariantJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right hmn 1))
    (fun _ _ _ => sq_nonneg _)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_sub_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S V : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (S - V) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g m S +
        covariantJetNormSq (I := I) (M := M) g m V) := by
  rw [sub_eq_add_neg]
  simpa only [covariantJetNormSq_neg] using covariantJetNormSq_add_le g m S (-V)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem covariantJetNormSq_zero
    (g : SmoothRiemannianMetric I M) {r s m : ℕ} :
    covariantJetNormSq (I := I) (M := M) g m
        (0 : SmoothCcTensor g r s) = 0 := by
  unfold covariantJetNormSq
  apply Finset.sum_eq_zero
  intro q _
  rw [iteratedCovGrad_zero_section, norm_zero, zero_pow (by norm_num)]

end DifferentialGeometry.Analysis.Sobolev
