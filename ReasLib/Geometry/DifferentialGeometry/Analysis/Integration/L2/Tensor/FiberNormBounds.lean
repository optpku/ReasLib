/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Algebra.Order.Chebyshev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero tensorInnerPointwise)
open DifferentialGeometry.Analysis.Elliptic


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Integral.L2.SmoothCcTensor.continuous_riemannianFiberNormSq
    {g : SmoothRiemannianMetric I M} {r s : ℕ} (S : SmoothCcTensor g r s) :
    Continuous (fun x => riemannianFiberNormSq g r s x (S.toSection x)) := by
  refine S.continuous_inner_self.congr fun x => ?_
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, ← SmoothCcTensor.toFun_apply]

namespace Sobolev

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) :
    tensorL2Norm g r s S.toFun ^ 2 =
      ∫ x, riemannianFiberNormSq g r s x (S.toSection x)
        ∂(riemannianVolumeMeasure I M g) := by
  exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq g r s _

end Sobolev

namespace Elliptic

open DifferentialGeometry.Analysis.Sobolev

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    tensorL2Norm (I := I) (M := M) g 0 s S.toFun ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs g 0 s S

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem integrable_riemannianFiberNormSq_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) :
    MeasureTheory.Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hmem := SmoothCcTensor.memL2_toFun (I := I) (M := M) S
  have hmem' :
      MeasureTheory.Integrable
        (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S.toFun x) (S.toFun x))
        (riemannianVolumeMeasure (I := I) (M := M) g) := hmem
  refine hmem'.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [SmoothCcTensor.toFun_apply]
  exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x
    (S.toSection x)).symm

end Elliptic

namespace Sobolev

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem norm_sq_eq_integral_riemannianFiberNormSq
    {g : SmoothRiemannianMetric I M} {r s : ℕ} (X : SmoothCcTensor g r s) :
    ‖X‖ ^ 2 = ∫ x, riemannianFiberNormSq g r s x (X.toSection x) ∂riemannianVolumeMeasure I M g := by
  rw [SmoothCcTensor.norm_def, tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (C : SmoothCcTensor g r s) (F : M → ℝ)
    (hF_int : MeasureTheory.Integrable F (riemannianVolumeMeasure I M g))
    (hpt : ∀ x : M,
      riemannianFiberNormSq g r s x (C.toSection x) ≤ F x) :
    ‖C‖ ^ 2 ≤ ∫ x, F x ∂(riemannianVolumeMeasure I M g) := by
  rw [norm_sq_eq_integral_riemannianFiberNormSq]
  exact MeasureTheory.integral_mono
    (integrable_riemannianFiberNormSq_toSection g r s C) hF_int hpt

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
theorem norm_sq_le_of_riemannianFiberNormSq_le
    (g : SmoothRiemannianMetric I M) {a b a' b' : ℕ}
    (X : SmoothCcTensor g a b) (Y : SmoothCcTensor g a' b') {K : ℝ}
    (h : ∀ x : M, riemannianFiberNormSq g a b x (X.toSection x) ≤
      K * riemannianFiberNormSq g a' b' x (Y.toSection x)) :
    ‖X‖ ^ 2 ≤ K * ‖Y‖ ^ 2 := by
  have hh := normSq_le_integral_of_pointwise_fiberNormSq_le_rs g a b X _
    ((integrable_riemannianFiberNormSq_toSection g _ _ Y).const_mul K) h
  rwa [MeasureTheory.integral_const_mul, ← norm_sq_eq_integral_riemannianFiberNormSq] at hh

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Integrate a finite pointwise bound in a second metric. The volume
comparison supplies the extra factor. The tensors may all have different
covariant and contravariant ranks. -/
theorem norm_sq_le_of_riemannianFiberNormSq_le_sum_of_volume_le
    {g g' : SmoothRiemannianMetric I M} {a b : ℕ} (X : SmoothCcTensor g a b)
    {ι : Type*} (u : Finset ι) (r s : ι → ℕ) (Y : ∀ i, SmoothCcTensor g' (r i) (s i))
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hμ : riemannianVolumeMeasure I M g ≤ ENNReal.ofReal c • riemannianVolumeMeasure I M g')
    (h : ∀ x, riemannianFiberNormSq g a b x (X.toSection x) ≤
      K * ∑ i ∈ u, riemannianFiberNormSq g' (r i) (s i) x ((Y i).toSection x)) :
    ‖X‖ ^ 2 ≤ c * (K * ∑ i ∈ u, ‖Y i‖ ^ 2) := by
  let R := fun i x => riemannianFiberNormSq g' (r i) (s i) x ((Y i).toSection x)
  let F := fun x => K * ∑ i ∈ u, R i x
  have hR : ∀ i ∈ u, Integrable (R i) (riemannianVolumeMeasure I M g') :=
    fun i _ => integrable_riemannianFiberNormSq_toSection g' _ _ (Y i)
  have hF : Integrable F (ENNReal.ofReal c • riemannianVolumeMeasure I M g') :=
    ((integrable_finsetSum u hR).const_mul K).smul_measure ENNReal.ofReal_ne_top
  refine (normSq_le_integral_of_pointwise_fiberNormSq_le_rs g a b X F
    (hF.mono_measure hμ) h).trans ?_
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg hK
    (Finset.sum_nonneg fun _ _ => riemannianFiberNormSq_nonneg _ _ _ x _)
  refine (integral_mono_measure hμ (Filter.Eventually.of_forall hF0) hF).trans_eq ?_
  dsimp only [F]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, integral_const_mul,
    integral_finsetSum u hR]
  exact congrArg (fun t => c * (K * t))
    (Finset.sum_congr rfl fun i _ => (norm_sq_eq_integral_riemannianFiberNormSq (Y i)).symm)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Squared L² control by a finite family of pointwise squared norms. -/
theorem norm_sq_le_of_riemannianFiberNormSq_le_sum
    {g : SmoothRiemannianMetric I M} {a b : ℕ} (X : SmoothCcTensor g a b)
    {ι : Type*} (u : Finset ι) (r s : ι → ℕ) (Y : ∀ i, SmoothCcTensor g (r i) (s i))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, riemannianFiberNormSq g a b x (X.toSection x) ≤
      K * ∑ i ∈ u, riemannianFiberNormSq g (r i) (s i) x ((Y i).toSection x)) :
    ‖X‖ ^ 2 ≤ K * ∑ i ∈ u, ‖Y i‖ ^ 2 := by
  simpa only [one_mul] using norm_sq_le_of_riemannianFiberNormSq_le_sum_of_volume_le
    X u r s Y zero_le_one hK (by simp) h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem norm_le_of_pointwise_fiberNormSq_bound_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (C : SmoothCcTensor g r s) (B : ℝ)
    (hpt : ∀ x : M,
      riemannianFiberNormSq g r s x (C.toSection x) ≤ B) :
    ‖C‖ ^ 2 ≤ B * (riemannianVolumeMeasure I M g Set.univ).toReal := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  simpa only [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    mul_comm] using
    normSq_le_integral_of_pointwise_fiberNormSq_le_rs g r s C _ (integrable_const B) hpt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- An L² comparison between two metrics from a pointwise bound by a
finite sum of fibre norms. -/
theorem norm_le_of_fiberNorm_le_sum_of_volume_le
    {g g' : SmoothRiemannianMetric I M} {a b : ℕ} (X : SmoothCcTensor g a b)
    {ι : Type*} (u : Finset ι) (r s : ι → ℕ) (Y : ∀ i, SmoothCcTensor g' (r i) (s i))
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hμ : riemannianVolumeMeasure I M g ≤ ENNReal.ofReal c • riemannianVolumeMeasure I M g')
    (h : ∀ x, Real.sqrt (riemannianFiberNormSq g a b x (X.toSection x)) ≤
      K * ∑ i ∈ u, Real.sqrt (riemannianFiberNormSq g' (r i) (s i) x ((Y i).toSection x))) :
    ‖X‖ ≤ Real.sqrt (u.card * c) * K * ∑ i ∈ u, ‖Y i‖ := by
  let R := fun i x => riemannianFiberNormSq g' (r i) (s i) x ((Y i).toSection x)
  have hR : ∀ i x, 0 ≤ R i x := fun i x => riemannianFiberNormSq_nonneg _ _ _ x _
  have hpt : ∀ x, riemannianFiberNormSq g a b x (X.toSection x) ≤
      (u.card * K ^ 2) * ∑ i ∈ u, R i x := by
    intro x
    have hcs := sq_sum_le_card_mul_sum_sq (s := u) (f := fun i => Real.sqrt (R i x))
    rw [Finset.sum_congr (s₂ := u) (g := fun i => R i x) rfl
      (fun i _ => Real.sq_sqrt (hR i x))] at hcs
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
    rw [Real.sq_sqrt (riemannianFiberNormSq_nonneg _ _ _ x _), mul_pow] at hsq
    refine hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg K)).trans_eq ?_)
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (norm_sq_le_of_riemannianFiberNormSq_le_sum_of_volume_le X u r s Y hc
    (K := u.card * K ^ 2) (by positivity) hμ hpt).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := u) (f := fun i => ‖Y i‖) (fun i _ => norm_nonneg _))
    (by positivity : 0 ≤ u.card * K ^ 2)) hc).trans_eq ?_
  ring

end Sobolev

namespace Elliptic

open DifferentialGeometry.Analysis.Sobolev

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorL2Norm_le_of_pointwise_fiberNormSq_bound_two
    (g : SmoothRiemannianMetric I M) {a b c : ℕ}
    (A : SmoothCcTensor g 0 a) (B : SmoothCcTensor g 0 b)
    (Curv : SmoothCcTensor g 0 c) (C : ℝ) (hC : 0 ≤ C)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (Curv.toSection x) ≤
        C ^ 2 *
          (riemannianFiberNormSq (I := I) (M := M) g 0 a x (A.toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g 0 b x (B.toSection x))) :
    ‖Curv‖ ≤ C * (‖A‖ + ‖B‖) := by
  have hA := integrable_riemannianFiberNormSq_toSection g 0 a A
  have hB := integrable_riemannianFiberNormSq_toSection g 0 b B
  have hbound := normSq_le_integral_of_pointwise_fiberNormSq_le_rs g 0 c Curv _
    ((hA.add hB).const_mul (C ^ 2)) hpt
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add hA hB,
    ← norm_sq_eq_integral_riemannianFiberNormSq, ← norm_sq_eq_integral_riemannianFiberNormSq] at hbound
  refine le_of_sq_le_sq (hbound.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)])
    (sq_nonneg C)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum
    (g : SmoothRiemannianMetric I M) {c : ℕ} (N : ℕ) (v : ℕ → ℕ)
    (T : ∀ i, SmoothCcTensor g 0 (v i)) (Curv : SmoothCcTensor g 0 c) (C : ℝ) (hC : 0 ≤ C)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (Curv.toSection x) ≤
        C ^ 2 * ∑ i ∈ Finset.range N,
          riemannianFiberNormSq (I := I) (M := M) g 0 (v i) x ((T i).toSection x)) :
    ‖Curv‖ ≤ C * ∑ i ∈ Finset.range N, ‖T i‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (norm_sq_le_of_riemannianFiberNormSq_le_sum Curv (Finset.range N)
    (fun _ => 0) v T (sq_nonneg C) hpt).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _))
      (sq_nonneg C))

end Elliptic
end Analysis
end DifferentialGeometry

end
