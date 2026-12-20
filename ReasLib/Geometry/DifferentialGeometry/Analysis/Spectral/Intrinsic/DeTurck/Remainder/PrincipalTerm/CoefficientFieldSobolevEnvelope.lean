/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.ProductBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.SpectralGarding
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Convex.LogConvexSequence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScale
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.ConnectionLaplacian.CommutatorCoefficientTame
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.ChartSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiniteProductHolder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ResolventFactorization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedMixedTensor
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.CurvatureCommutatorJetTower
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section BalLadder

variable (g₀ : SmoothRiemannianMetric I M)

lemma tensorHs_norm_mul_le_ball_mul_tensorHs (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀)
    (T₀ : SmoothCcTensor g₀ 0 2)
    (hball : ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ ≤ R₀)
    {u v γ : ℕ} (hv : v ≤ γ) (hsum : u + v ≤ (a + 2) + γ) (hu : u ≤ γ ∨ u ≤ a + 2) :
    ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((u : ℕ) : ℝ) T₀‖ *
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((v : ℕ) : ℝ) T₀‖ ≤
    R₀ * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((γ : ℕ) : ℝ) T₀‖ := by
  set f : ℕ → ℝ := fun k => ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((k : ℕ) : ℝ) T₀‖
    with hf_def
  have hf_nn : ∀ k, 0 ≤ f k := fun k => norm_nonneg _
  have hf_mono : ∀ {k k' : ℕ}, k ≤ k' → f k ≤ f k' := by
    intro k k' hk
    exact ccToHs_norm_mono g₀ 2 (by exact_mod_cast hk) T₀
  have hf_lc : ∀ k, f (k + 1) ^ 2 ≤ f (k + 2) * f k := fun k =>
    ccTensorToHs_norm_logConvex (I := I) (M := M) g₀ T₀ k
  have hf_ball : ∀ k, k ≤ a + 2 → f k ≤ R₀ := by
    intro k hk
    have h1 : f k ≤ f (a + 2) := hf_mono hk
    have h2 : f (a + 2) = ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ :=
      ccTensorToHs_norm_order_congr (I := I) (M := M) g₀ (by push_cast; ring) T₀
    rw [h2] at h1
    exact le_trans h1 hball
  rcases hu with huγ | hua
  · exact Convex.logConvex_extreme_product_le hf_nn hf_lc (fun {k k'} h => hf_mono h) hf_ball
      huγ hv hsum
  · have h1 : f u ≤ R₀ := hf_ball u hua
    have h2 : f v ≤ f γ := hf_mono hv
    calc f u * f v ≤ R₀ * f v := mul_le_mul_of_nonneg_right h1 (hf_nn v)
      _ ≤ R₀ * f γ := mul_le_mul_of_nonneg_left h2 hR₀

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma iteratedCovGrad_le_of_sq_envelope_bound (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa)
    (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2)
    (henv : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
        Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
          εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2)
    (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ≤
      Real.sqrt (Kc i) * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) +
        εa * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ := by
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ :=
    Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (Kc i) * (1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) +
      εa * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ := by
    have := Real.sqrt_nonneg (Kc i)
    have := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀)
    nlinarith
  refine le_of_sq_le_sq ?_ hrhs_nn
  have hsq_sum : ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2 ≤
      (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ^ 2 :=
    DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun j => norm_nonneg _)
  have hKsq : Real.sqrt (Kc i) ^ 2 = Kc i := Real.sq_sqrt (hKc_nn i)
  have h := henv i
  nlinarith [h, hsq_sum, hKc_nn i, hS_nn, Real.sqrt_nonneg (Kc i), hεa_nn,
    norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Kc i)) hS_nn)
      (mul_nonneg hεa_nn (norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀))),
    mul_nonneg (Real.sqrt_nonneg (Kc i))
      (mul_nonneg hεa_nn (norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀)))]

lemma exists_iteratedCovGrad_le_const_mul_tensorHs (g₀ : SmoothRiemannianMetric I M) :
    ∃ CJ : ℕ → ℝ, (∀ j, 0 ≤ CJ j) ∧
      ∀ (j : ℕ) (T : SmoothCcTensor g₀ 0 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
          CJ j * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((j : ℕ) : ℝ) T‖ := by
  classical
  have hfam := fun n => hsJet_le
    (I := I) (M := M) g₀ 2 n
  choose CJ hCJ using hfam
  refine ⟨CJ, fun j => (hCJ j).1, fun j T => ?_⟩
  refine le_trans ?_ ((hCJ j).2 T)
  exact Finset.single_le_sum
    (f := fun b => ‖iteratedCovGrad (I := I) g₀ 0 2 b T‖)
    (fun b _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
lemma tensorL2NormSq_le_of_pointwise_fiberNormSq_le_two_sum (g : SmoothRiemannianMetric I M)
    {rz sz : ℕ} (Z : SmoothCcTensor g rz sz)
    (n1 n2 : ℕ) (c1 c2 : ℕ → ℝ)
    (rw1 sw1 : ℕ → ℕ) (F1 : (i : ℕ) → SmoothCcTensor g (rw1 i) (sw1 i))
    (rw2 sw2 : ℕ → ℕ) (F2 : (i : ℕ) → SmoothCcTensor g (rw2 i) (sw2 i))
    (hpt : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g rz sz x (Z.toSection x) ≤
      (∑ i ∈ Finset.range n1,
        c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
          ((F1 i).toSection x)) +
      ∑ i ∈ Finset.range n2,
        c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
          ((F2 i).toSection x)) :
    ‖Z‖ ^ 2 ≤ (∑ i ∈ Finset.range n1, c1 i * ‖F1 i‖ ^ 2) +
      ∑ i ∈ Finset.range n2, c2 i * ‖F2 i‖ ^ 2 := by
  have hint1 : ∀ i ∈ Finset.range n1, MeasureTheory.Integrable
      (fun x => c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
        ((F1 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun i _ => (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g
      (rw1 i) (sw1 i) (F1 i)).const_mul _
  have hint2 : ∀ i ∈ Finset.range n2, MeasureTheory.Integrable
      (fun x => c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
        ((F2 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun i _ => (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g
      (rw2 i) (sw2 i) (F2 i)).const_mul _
  have hint : MeasureTheory.Integrable
      (fun x =>
        (∑ i ∈ Finset.range n1,
          c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
            ((F1 i).toSection x)) +
        ∑ i ∈ Finset.range n2,
          c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
            ((F2 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    ((MeasureTheory.integrable_finsetSum _ hint1).add
      (MeasureTheory.integrable_finsetSum _ hint2))
  have h1 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g rz sz
    Z _ hint hpt
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ hint1)
    (MeasureTheory.integrable_finsetSum _ hint2),
    MeasureTheory.integral_finsetSum _ hint1,
    MeasureTheory.integral_finsetSum _ hint2] at h1
  refine le_trans h1 (le_of_eq ?_)
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g
        (rw1 i) (sw1 i)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g
        (rw2 i) (sw2 i)]

lemma exists_iteratedCovGrad_oneMinusConnLapSmoothIter_le_mul_tensorHs
    (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa) :
    ∃ CC : ℕ → ℕ → ℝ, (∀ γ q, 0 ≤ CC γ q) ∧
      ∀ (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
              εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2) →
        ∀ (γ q : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 2 2 γ
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ ≤
            CC γ q * (1 + ‖ccTensorToHs (I := I) (M := M) g₀ 2
              ((γ + 2 * q + 2 : ℕ) : ℝ) T₀‖) := by
  classical
  obtain ⟨cit, hcit_nn, hcit⟩ := exists_iteratedCovGrad_connLapSmoothingIterate_window_le (I := I)
    (M := M) g₀ 2 2
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  refine ⟨fun γ q => cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
      (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)),
    fun γ q => mul_nonneg (hcit_nn γ q) (Finset.sum_nonneg (fun b _ => by
      have h1 : 0 ≤ ∑ j ∈ Finset.range (b + 2), CJ j :=
        Finset.sum_nonneg (fun j _ => hCJ_nn j)
      have h2 := Real.sqrt_nonneg (Kc b)
      have h3 := hCJ_nn (b + 2)
      nlinarith)), ?_⟩
  intro C₀ T₀ henv γ q
  set fT : ℝ := ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((γ + 2 * q + 2 : ℕ) : ℝ) T₀‖
    with hfdef
  have hf_nn : 0 ≤ fT := norm_nonneg _
  refine le_trans (hcit γ q C₀) ?_
  have hterm : ∀ b ∈ Finset.range (γ + 2 * q + 1),
      ‖iteratedCovGrad (I := I) g₀ 2 2 b C₀‖ ≤
        (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)) *
          (1 + fT) := by
    intro b hb
    have hbmem := Finset.mem_range.mp hb
    refine le_trans (iteratedCovGrad_le_of_sq_envelope_bound (I := I) (M := M) g₀ Kc hKc_nn εa
      hεa_nn C₀ T₀ henv b) ?_
    have hjets : ∀ j ∈ Finset.range (b + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ≤ CJ j * fT := by
      intro j hj
      have hjb := Finset.mem_range.mp hj
      refine le_trans (hCJ j T₀) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn j)
      exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
    have hsum : ∑ j ∈ Finset.range (b + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ≤
        (∑ j ∈ Finset.range (b + 2), CJ j) * fT := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hjets
    have htop : ‖iteratedCovGrad (I := I) g₀ 0 2 (b + 2) T₀‖ ≤ CJ (b + 2) * fT := by
      refine le_trans (hCJ (b + 2) T₀) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn (b + 2))
      exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
    have hCJsum_nn : 0 ≤ ∑ j ∈ Finset.range (b + 2), CJ j :=
      Finset.sum_nonneg (fun j _ => hCJ_nn j)
    nlinarith [Real.sqrt_nonneg (Kc b), hεa_nn, hCJ_nn (b + 2), hf_nn, hsum, htop,
      mul_nonneg (Real.sqrt_nonneg (Kc b)) hCJsum_nn,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Kc b)) hCJsum_nn) hf_nn]
  calc cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
      ‖iteratedCovGrad (I := I) g₀ 2 2 b C₀‖
      ≤ cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
          (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)) *
            (1 + fT) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (hcit_nn γ q)
    _ = cit γ q * (∑ b ∈ Finset.range (γ + 2 * q + 1),
          (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2))) *
            (1 + fT) := by
        rw [← Finset.sum_mul]
        ring

lemma riemannianFiberNormSq_iteratedCovGrad_oneMinusConnLapSmoothIter_le_sq_tensorHs
    (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa) :
    ∃ CCS : ℕ → ℕ → ℝ, (∀ γ q, 0 ≤ CCS γ q) ∧
      ∀ (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
              εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2) →
        ∀ (γ q : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + γ) x
              ((iteratedCovGrad (I := I) g₀ 2 2 γ
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)).toSection x) ≤
            (CCS γ q * (1 + ‖ccTensorToHs (I := I) (M := M) g₀ 2
              ((γ + (Module.finrank ℝ E / 2 + 2) + 2 * q + 1 : ℕ) : ℝ) T₀‖)) ^ 2 := by
  classical
  obtain ⟨CC, hCC_nn, hCC⟩ := exists_iteratedCovGrad_oneMinusConnLapSmoothIter_le_mul_tensorHs
    (I := I) (M := M) g₀ Kc hKc_nn εa hεa_nn
  have hfam := fun γ : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 2 (2 + γ)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun γ q => Csh γ * ∑ t ∈ Finset.range w, CC (γ + t) q,
    fun γ q => mul_nonneg (hCsh_nn γ) (Finset.sum_nonneg (fun t _ => hCC_nn (γ + t) q)),
    ?_⟩
  intro C₀ T₀ henv γ q x
  dsimp only
  set fT : ℝ := ‖ccTensorToHs (I := I) (M := M) g₀ 2
    ((γ + w + 2 * q + 1 : ℕ) : ℝ) T₀‖ with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh γ (iteratedCovGrad (I := I) g₀ 2 2 γ
    (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 2 (2 + γ) t
          (iteratedCovGrad (I := I) g₀ 2 2 γ
            (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀))‖ ^ 2 ≤
        (CC (γ + t) q * (1 + fT)) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 2 (2 + γ) t
        (iteratedCovGrad (I := I) g₀ 2 2 γ
          (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀))‖ =
        ‖iteratedCovGrad (I := I) g₀ 2 2 (γ + t)
          (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ :=
      Analysis.Sobolev.norm_iteratedCovGrad_comp g₀ 2 2 γ t
        (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)
    rw [hcomp]
    have hb := hCC C₀ T₀ henv (γ + t) q
    have hmono : ‖ccTensorToHs (I := I) (M := M) g₀ 2
        ((γ + t + 2 * q + 2 : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 2 2 (γ + t)
        (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ ≤
        CC (γ + t) q * (1 + fT) := by
      refine le_trans hb ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCC_nn (γ + t) q)
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh γ))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2 ≤
        (∑ t ∈ Finset.range w, CC (γ + t) q * (1 + fT)) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCC_nn (γ + t) q) (by linarith))
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh γ ^ 2 * ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2
      ≤ Csh γ ^ 2 * ((∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh γ * ∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 := by ring

lemma exists_iteratedCovGrad_rawTensorConnLapSmooth_le_mul_tensorHs
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDL : ℕ → ℝ, (∀ l, 0 ≤ CDL l) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (l : ℕ),
        ‖iteratedCovGrad (I := I) g₀ 0 2 l
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ ≤
          CDL l * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((l + 2 : ℕ) : ℝ) T₀‖ := by
  classical
  obtain ⟨cL, hcL_nn, hcL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_window_le (I := I)
    (M := M) g₀ 0 2
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  refine ⟨fun l => cL l * ∑ b ∈ Finset.range (l + 3), CJ b,
    fun l => mul_nonneg (hcL_nn l) (Finset.sum_nonneg (fun b _ => hCJ_nn b)), ?_⟩
  intro T₀ l
  refine le_trans (hcL l T₀) ?_
  have hterm : ∀ b ∈ Finset.range (l + 3),
      ‖iteratedCovGrad (I := I) g₀ 0 2 b T₀‖ ≤
        CJ b * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((l + 2 : ℕ) : ℝ) T₀‖ := by
    intro b hb
    have hbl := Finset.mem_range.mp hb
    refine le_trans (hCJ b T₀) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn b)
    exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
  calc cL l * ∑ b ∈ Finset.range (l + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 b T₀‖
      ≤ cL l * ∑ b ∈ Finset.range (l + 3),
          CJ b * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((l + 2 : ℕ) : ℝ) T₀‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (hcL_nn l)
    _ = cL l * (∑ b ∈ Finset.range (l + 3), CJ b) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((l + 2 : ℕ) : ℝ) T₀‖ := by
        rw [← Finset.sum_mul]
        ring

lemma riemannianFiberNormSq_iteratedCovGrad_rawTensorConnLapSmooth_le_sq_tensorHs
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDS : ℕ → ℝ, (∀ l, 0 ≤ CDS l) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)).toSection x) ≤
          (CDS l * ‖ccTensorToHs (I := I) (M := M) g₀ 2
            ((l + (Module.finrank ℝ E / 2 + 2) + 1 : ℕ) : ℝ) T₀‖) ^ 2 := by
  classical
  obtain ⟨CDL, hCDL_nn, hCDL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_le_mul_tensorHs
    (I := I) (M := M) g₀
  have hfam := fun l : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + l)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun l => Csh l * ∑ t ∈ Finset.range w, CDL (l + t),
    fun l => mul_nonneg (hCsh_nn l) (Finset.sum_nonneg (fun t _ => hCDL_nn (l + t))), ?_⟩
  intro T₀ l x
  dsimp only
  set fT : ℝ := ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((l + w + 1 : ℕ) : ℝ) T₀‖
    with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh l (iteratedCovGrad (I := I) g₀ 0 2 l
    (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + l) t
          (iteratedCovGrad (I := I) g₀ 0 2 l
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀))‖ ^ 2 ≤
        (CDL (l + t) * fT) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 0 (2 + l) t
        (iteratedCovGrad (I := I) g₀ 0 2 l
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀))‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (l + t)
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ :=
      Analysis.Sobolev.norm_iteratedCovGrad_comp g₀ 0 2 l t
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)
    rw [hcomp]
    have hb := hCDL T₀ (l + t)
    have hmono : ‖ccTensorToHs (I := I) (M := M) g₀ 2
        ((l + t + 2 : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 0 2 (l + t)
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ ≤ CDL (l + t) * fT := by
      refine le_trans hb ?_
      exact mul_le_mul_of_nonneg_left hmono (hCDL_nn (l + t))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh l))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2 ≤
        (∑ t ∈ Finset.range w, CDL (l + t) * fT) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCDL_nn (l + t)) hfT_nn)
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh l ^ 2 * ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2
      ≤ Csh l ^ 2 * ((∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh l * ∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 := by ring

lemma riemannianFiberNormSq_iteratedCovGrad_le_sq_tensorHs (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDS0 : ℕ → ℝ, (∀ β, 0 ≤ CDS0 β) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (β : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + β) x
            ((iteratedCovGrad (I := I) g₀ 0 2 β T₀).toSection x) ≤
          (CDS0 β * ‖ccTensorToHs (I := I) (M := M) g₀ 2
            ((β + (Module.finrank ℝ E / 2 + 1) : ℕ) : ℝ) T₀‖) ^ 2 := by
  classical
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  have hfam := fun β : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + β)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun β => Csh β * ∑ t ∈ Finset.range w, CJ (β + t),
    fun β => mul_nonneg (hCsh_nn β) (Finset.sum_nonneg (fun t _ => hCJ_nn (β + t))), ?_⟩
  intro T₀ β x
  dsimp only
  set fT : ℝ := ‖ccTensorToHs (I := I) (M := M) g₀ 2
    ((β + (Module.finrank ℝ E / 2 + 1) : ℕ) : ℝ) T₀‖ with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh β (iteratedCovGrad (I := I) g₀ 0 2 β T₀) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + β) t
          (iteratedCovGrad (I := I) g₀ 0 2 β T₀)‖ ^ 2 ≤ (CJ (β + t) * fT) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 0 (2 + β) t
        (iteratedCovGrad (I := I) g₀ 0 2 β T₀)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (β + t) T₀‖ :=
      Analysis.Sobolev.norm_iteratedCovGrad_comp g₀ 0 2 β t T₀
    rw [hcomp]
    have hb := hCJ (β + t) T₀
    have hmono : ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((β + t : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact ccTensorToHs_norm_monotone g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 0 2 (β + t) T₀‖ ≤ CJ (β + t) * fT :=
      le_trans hb (mul_le_mul_of_nonneg_left hmono (hCJ_nn (β + t)))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh β))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2 ≤
        (∑ t ∈ Finset.range w, CJ (β + t) * fT) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCJ_nn (β + t)) hfT_nn)
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh β ^ 2 * ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2
      ≤ Csh β ^ 2 * ((∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh β * ∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 := by ring

end BalLadder

end Spectral
end Analysis
end DifferentialGeometry

end
