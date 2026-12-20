/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Convex.LogConvexSequence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.IntegratedSecondOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Tensor

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem exists_moserTameProduct_iteratedCovGrad_l2Norm_le
    (g : SmoothRiemannianMetric I M) (p q k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Integral.L2.SmoothCcTensor g 0 p) (w : Integral.L2.SmoothCcTensor g 0 q)
        (P : Integral.L2.SmoothCcTensor g 0 (p + q)) (Λ Λ₀ : ℝ), 0 ≤ Λ → 0 ≤ Λ₀ →
        (∀ (x : M) (i : ℕ), i ≤ k →
          riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 p i c).toSection x) ≤ Λ ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 q x (w.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 (p + q + k) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
                (p + q) k P).toSection x) ≤
            (∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) ^ 2 *
                (riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                      (I := I) g 0 p i c).toSection x) *
                  riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                      (k - i) w).toSection x)))) →
        Integral.L2.tensorL2Norm (I := I) g 0 (p + q + k)
            (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q) k P).toFun ≤
          C * (Λ * ∑ i ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (q + i)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q i w).toFun
              + Λ₀ * ∑ i ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (p + i)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                      (I := I) g 0 p i c).toFun) := by
  classical
  refine ⟨(2 : ℝ) ^ k, by positivity, ?_⟩
  intro c w P Λ Λ₀ hΛ hΛ₀ hc hw hP
  set Tw : ∀ i, Integral.L2.SmoothCcTensor g 0 (q + (k - i)) :=
    fun i => DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
      (k - i) w with hTw_def
  have hpt :
      ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (p + q + k) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
              (p + q) k P).toSection x) ≤
          ((2 : ℝ) ^ k * Λ) ^ 2 * ∑ i ∈ Finset.range (k + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x ((Tw i).toSection x) := by
    intro x
    refine le_trans (hP x) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi_le : i ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi
    have hcΛ : riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
        ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 p i c).toSection x) ≤ Λ ^ 2 := hc x i hi_le
    have hc_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
        ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i c).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (p + i) x _
    have hw_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x
      ((Tw i).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (q + (k - i)) x _
    have hchoose : ((k.choose i : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 : (k.choose i : ℝ) ≤ (2 : ℝ) ^ k := by
        have := Nat.choose_le_two_pow (n := k) (k := i)
        calc (k.choose i : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
          _ = (2 : ℝ) ^ k := by push_cast; ring
      have h0 : (0 : ℝ) ≤ (k.choose i : ℝ) := by positivity
      nlinarith only [h1, h0]
    have hchoose_nn : (0 : ℝ) ≤ ((k.choose i : ℝ)) ^ 2 := by positivity
    calc (k.choose i : ℝ) ^ 2 *
            (riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 p i c).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x ((Tw i).toSection x))
        ≤ ((2 : ℝ) ^ k) ^ 2 * (Λ ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x
                ((Tw i).toSection x)) := by
          apply mul_le_mul hchoose ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hcΛ hw_nn
      _ = ((2 : ℝ) ^ k * Λ) ^ 2 *
            riemannianFiberNormSq (I := I) (M := M) g 0 (q + (k - i)) x ((Tw i).toSection x) := by
          ring
  have hpack :
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q) k P‖ ≤
        ((2 : ℝ) ^ k * Λ) * ∑ i ∈ Finset.range (k + 1), ‖Tw i‖ :=
    tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g (k + 1)
      (fun i => q + (k - i)) Tw
      (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q) k P)
      ((2 : ℝ) ^ k * Λ) (by positivity) hpt
  have hreindex : (∑ i ∈ Finset.range (k + 1), ‖Tw i‖) =
      ∑ i ∈ Finset.range (k + 1),
        ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q i w‖ := by
    have := Finset.sum_range_reflect
      (fun i => ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q i w‖) (k + 1)
    simpa [hTw_def, Nat.succ_sub_one] using this
  rw [hreindex] at hpack
  rw [Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q) k P)] at hpack
  have hsum_w_eq : (∑ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q i w‖) =
      ∑ i ∈ Finset.range (k + 1),
        Integral.L2.tensorL2Norm (I := I) g 0 (q + i)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q i w).toFun :=
    Finset.sum_congr rfl (fun i _ => Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M) _)
  rw [hsum_w_eq] at hpack
  set Sw : ℝ := ∑ i ∈ Finset.range (k + 1),
      Integral.L2.tensorL2Norm (I := I) g 0 (q + i)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 q i w).toFun with hSw_def
  set Sc : ℝ := ∑ i ∈ Finset.range (k + 1),
      Integral.L2.tensorL2Norm (I := I) g 0 (p + i)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 p i c).toFun with hSc_def
  have hSw_nn : 0 ≤ Sw :=
    Finset.sum_nonneg (fun i _ => Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (q + i) _)
  have hSc_nn : 0 ≤ Sc :=
    Finset.sum_nonneg (fun i _ => Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (p + i) _)
  calc Integral.L2.tensorL2Norm (I := I) g 0 (p + q + k)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q) k P).toFun
      ≤ (2 : ℝ) ^ k * Λ * Sw := hpack
    _ ≤ (2 : ℝ) ^ k * (Λ * Sw + Λ₀ * Sc) := by
        have hexp : (2 : ℝ) ^ k * (Λ * Sw + Λ₀ * Sc)
            = (2 : ℝ) ^ k * Λ * Sw + (2 : ℝ) ^ k * (Λ₀ * Sc) := by ring
        have hnn : 0 ≤ (2 : ℝ) ^ k * (Λ₀ * Sc) :=
          mul_nonneg (by positivity) (mul_nonneg hΛ₀ hSc_nn)
        rw [hexp]; linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem exists_moserTameProduct_three_iteratedCovGrad_l2Norm_le
    (g : SmoothRiemannianMetric I M) (p q r k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Integral.L2.SmoothCcTensor g 0 p) (b : Integral.L2.SmoothCcTensor g 0 q)
        (c : Integral.L2.SmoothCcTensor g 0 r)
        (P : Integral.L2.SmoothCcTensor g 0 (p + q + r)) (Λa Λb Λc : ℝ),
        0 ≤ Λa → 0 ≤ Λb → 0 ≤ Λc →
        (∀ (x : M) (i : ℕ), i ≤ k →
          riemannianFiberNormSq (I := I) (M := M) g 0 (p + i) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 p i a).toSection x) ≤ Λa ^ 2) →
        (∀ (x : M) (j : ℕ), j ≤ k →
          riemannianFiberNormSq (I := I) (M := M) g 0 (q + j) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 q j b).toSection x) ≤ Λb ^ 2) →
        (∀ (x : M) (l : ℕ), l ≤ k →
          riemannianFiberNormSq (I := I) (M := M) g 0 (r + l) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 r l c).toSection x) ≤ Λc ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 (p + q + r + k) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
                (p + q + r) k P).toSection x) ≤
            (∑ i ∈ Finset.range (k + 1),
              ((k.choose i : ℝ)) ^ 2 *
                (riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p
                      (k - i) a).toSection x) *
                  (∑ j ∈ Finset.range (i + 1),
                    ((i.choose j : ℝ)) ^ 2 *
                      (riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
                          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                            (i - j) b).toSection x) *
                        riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                            (I := I) g 0 r j c).toSection x)))))) →
        Integral.L2.tensorL2Norm (I := I) g 0 (p + q + r + k)
            (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
              (p + q + r) k P).toFun ≤
          C * (Λb * Λc * ∑ i ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (p + i)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i a).toFun
              + Λa * Λc * ∑ j ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (q + j)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q j b).toFun
              + Λa * Λb * ∑ l ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (r + l)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                      (I := I) g 0 r l c).toFun) := by
  classical
  refine ⟨Real.sqrt (k + 1) * (2 : ℝ) ^ (2 * k), by positivity, ?_⟩
  intro a b c P Λa Λb Λc hΛa hΛb hΛc ha hb hc hP
  set Ta : ∀ i, Integral.L2.SmoothCcTensor g 0 (p + (k - i)) :=
    fun i => DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p
      (k - i) a with hTa_def
  set D : ℝ := Real.sqrt (k + 1) * (2 : ℝ) ^ (2 * k) * (Λb * Λc) with hD_def
  have hD_nn : 0 ≤ D := by rw [hD_def]; positivity
  have hpt :
      ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (p + q + r + k) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
              (p + q + r) k P).toSection x) ≤
          D ^ 2 * ∑ i ∈ Finset.range (k + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x ((Ta i).toSection x) := by
    intro x
    refine le_trans (hP x) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi_le : i ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi
    have ha_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x
        ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p
          (k - i) a).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (p + (k - i)) x _
    have hinner :
        (∑ j ∈ Finset.range (i + 1),
            ((i.choose j : ℝ)) ^ 2 *
              (riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                    (i - j) b).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 r j c).toSection x)))
          ≤ ((k : ℝ) + 1) * ((2 : ℝ) ^ k) ^ 2 * (Λb ^ 2 * Λc ^ 2) := by
      have hbound : ∀ j ∈ Finset.range (i + 1),
          ((i.choose j : ℝ)) ^ 2 *
            (riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                  (i - j) b).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 r j c).toSection x))
            ≤ ((2 : ℝ) ^ k) ^ 2 * (Λb ^ 2 * Λc ^ 2) := by
        intro j hj
        have hj_le : j ≤ i := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
        have hjk : j ≤ k := le_trans hj_le hi_le
        have hij_k : i - j ≤ k := le_trans (Nat.sub_le i j) hi_le
        have hbΛ : riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
              (i - j) b).toSection x) ≤ Λb ^ 2 :=
          hb x (i - j) hij_k
        have hcΛ : riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
              (I := I) g 0 r j c).toSection x) ≤ Λc ^ 2 :=
          hc x j hjk
        have hb_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
              (i - j) b).toSection x) :=
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (q + (i - j)) x _
        have hc_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
              (I := I) g 0 r j c).toSection x) :=
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (r + j) x _
        have hchoose_i : ((i.choose j : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
          have h1 : (i.choose j : ℝ) ≤ (2 : ℝ) ^ k := by
            have hle := Nat.choose_le_two_pow (n := i) (k := j)
            calc (i.choose j : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast hle
              _ = (2 : ℝ) ^ i := by push_cast; ring
              _ ≤ (2 : ℝ) ^ k := by
                  apply pow_le_pow_right₀ (by norm_num) hi_le
          have h0 : (0 : ℝ) ≤ (i.choose j : ℝ) := by positivity
          nlinarith only [h1, h0]
        have hprod_le : riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
              (i - j) b).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 r j c).toSection x)
            ≤ Λb ^ 2 * Λc ^ 2 := by
          apply mul_le_mul hbΛ hcΛ hc_nn (by positivity)
        have hprod_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
              (i - j) b).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 r j c).toSection x) :=
          mul_nonneg hb_nn hc_nn
        exact mul_le_mul hchoose_i hprod_le hprod_nn (by positivity)
      refine le_trans (Finset.sum_le_sum hbound) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hik : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        have hii : i + 1 ≤ k + 1 := by omega
        calc ((i + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hii
          _ = (k : ℝ) + 1 := by push_cast; ring
      have hrest_nn : 0 ≤ ((2 : ℝ) ^ k) ^ 2 * (Λb ^ 2 * Λc ^ 2) := by positivity
      nlinarith only [hik, hrest_nn]
    have hchoose_k : ((k.choose i : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 : (k.choose i : ℝ) ≤ (2 : ℝ) ^ k := by
        have hle := Nat.choose_le_two_pow (n := k) (k := i)
        calc (k.choose i : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hle
          _ = (2 : ℝ) ^ k := by push_cast; ring
      have h0 : (0 : ℝ) ≤ (k.choose i : ℝ) := by positivity
      nlinarith only [h1, h0]
    have hinner_nn : 0 ≤ (∑ j ∈ Finset.range (i + 1),
        ((i.choose j : ℝ)) ^ 2 *
          (riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                (i - j) b).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 r j c).toSection x))) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (by positivity)
      exact mul_nonneg
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (q + (i - j)) x _)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (r + j) x _)
    have hDsq : D ^ 2 = ((k : ℝ) + 1) * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ 2) *
      (Λb ^ 2 * Λc ^ 2) := by
      rw [hD_def]
      have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h2 : ((2 : ℝ) ^ (2 * k)) = ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) := by
        rw [two_mul, pow_add]
      rw [mul_pow, mul_pow, hsq, h2]; ring
    calc ((k.choose i : ℝ)) ^ 2 *
            (riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p
                  (k - i) a).toSection x) *
              (∑ j ∈ Finset.range (i + 1),
                ((i.choose j : ℝ)) ^ 2 *
                  (riemannianFiberNormSq (I := I) (M := M) g 0 (q + (i - j)) x
                      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 q
                        (i - j) b).toSection x) *
                    riemannianFiberNormSq (I := I) (M := M) g 0 (r + j) x
                      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                        (I := I) g 0 r j c).toSection x))))
        ≤ ((2 : ℝ) ^ k) ^ 2 *
            (riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p
                  (k - i) a).toSection x) *
              (((k : ℝ) + 1) * ((2 : ℝ) ^ k) ^ 2 * (Λb ^ 2 * Λc ^ 2))) := by
          apply mul_le_mul hchoose_k _ _ (by positivity)
          · apply mul_le_mul_of_nonneg_left hinner ha_nn
          · exact mul_nonneg ha_nn hinner_nn
      _ = D ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 (p + (k - i)) x
            ((Ta i).toSection x) := by
          rw [hDsq, hTa_def]; ring
  have hpack :
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q + r) k P‖ ≤
        D * ∑ i ∈ Finset.range (k + 1), ‖Ta i‖ :=
    tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g (k + 1)
      (fun i => p + (k - i)) Ta
      (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q + r) k P)
      D hD_nn hpt
  have hreindex : (∑ i ∈ Finset.range (k + 1), ‖Ta i‖) =
      ∑ i ∈ Finset.range (k + 1),
        ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i a‖ := by
    have := Finset.sum_range_reflect
      (fun i => ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i a‖) (k + 1)
    simpa [hTa_def, Nat.succ_sub_one] using this
  rw [hreindex] at hpack
  rw [Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
          (p + q + r) k P)] at hpack
  have hsum_a_eq : (∑ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i a‖) =
      ∑ i ∈ Finset.range (k + 1),
        Integral.L2.tensorL2Norm (I := I) g 0 (p + i)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 p i a).toFun :=
    Finset.sum_congr rfl (fun i _ => Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M) _)
  rw [hsum_a_eq] at hpack
  set Sa : ℝ := ∑ i ∈ Finset.range (k + 1),
      Integral.L2.tensorL2Norm (I := I) g 0 (p + i)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 p i a).toFun with hSa_def
  set Sb : ℝ := ∑ j ∈ Finset.range (k + 1),
      Integral.L2.tensorL2Norm (I := I) g 0 (q + j)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 q j b).toFun with hSb_def
  set Sc : ℝ := ∑ l ∈ Finset.range (k + 1),
      Integral.L2.tensorL2Norm (I := I) g 0 (r + l)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
          (I := I) g 0 r l c).toFun with hSc_def
  have hSa_nn : 0 ≤ Sa :=
    Finset.sum_nonneg (fun i _ => Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (p + i) _)
  have hSb_nn : 0 ≤ Sb :=
    Finset.sum_nonneg (fun j _ => Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (q + j) _)
  have hSc_nn : 0 ≤ Sc :=
    Finset.sum_nonneg (fun l _ => Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (r + l) _)
  set C : ℝ := Real.sqrt (k + 1) * (2 : ℝ) ^ (2 * k) with hC_def
  have hC_nn : 0 ≤ C := by rw [hC_def]; positivity
  have hDeq : D = C * (Λb * Λc) := by rw [hD_def, hC_def]
  calc Integral.L2.tensorL2Norm (I := I) g 0 (p + q + r + k)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p + q + r) k P).toFun
      ≤ D * Sa := hpack
    _ = C * (Λb * Λc * Sa) := by rw [hDeq]; ring
    _ ≤ C * (Λb * Λc * Sa + Λa * Λc * Sb + Λa * Λb * Sc) := by
        have hnn1 : 0 ≤ Λa * Λc * Sb := by positivity
        have hnn2 : 0 ≤ Λa * Λb * Sc := by positivity
        apply mul_le_mul_of_nonneg_left _ hC_nn
        linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem exists_moserTameProduct_pi_iteratedCovGrad_l2Norm_le
    (g : SmoothRiemannianMetric I M) {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : (m : Fin n) → Integral.L2.SmoothCcTensor g 0 (p m))
        (P : Integral.L2.SmoothCcTensor g 0 (∑ m, p m)) (Λ : Fin n → ℝ) (K : ℝ),
        0 ≤ K →
        (∀ m, 0 ≤ Λ m) →
        (∀ (m : Fin n) (x : M) (i : ℕ), i ≤ k →
          riemannianFiberNormSq (I := I) (M := M) g 0 (p m + i) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m) i
                (c m)).toSection x) ≤
            (Λ m) ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 ((∑ m, p m) + k) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m,
                p m) k P).toSection x) ≤
            K * ∑ k' ∈ Finset.range (k + 1),
                  ∑ e ∈ Finset.Nat.antidiagonalTuple n k',
                    ∏ m : Fin n,
                      riemannianFiberNormSq (I := I) (M := M) g 0 (p m + e m) x
                          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
                            (p m) (e m) (c m)).toSection
                            x)) →
        Integral.L2.tensorL2Norm (I := I) g 0 ((∑ m, p m) + k)
            (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m,
              p m) k P).toFun ≤
          (C * Real.sqrt K) * ∑ m : Fin n,
                (∏ j ∈ Finset.univ.erase m, Λ j) *
                  ∑ i ∈ Finset.range (k + 1),
                    Integral.L2.tensorL2Norm (I := I) g 0 (p m + i)
                      (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0
                        (p m) i (c m)).toFun := by
  classical
  refine ⟨Real.sqrt (∑ k' ∈ Finset.range (k + 1),
      ((Finset.Nat.antidiagonalTuple n k').card : ℝ)), Real.sqrt_nonneg _, ?_⟩
  intro c P Λ K hK hΛ hjet hP
  set i₀ : Fin n := ⟨0, hn⟩ with hi₀
  set Tcard : ℝ := ∑ k' ∈ Finset.range (k + 1),
      ((Finset.Nat.antidiagonalTuple n k').card : ℝ) with hTcard
  have hTcard_nn : 0 ≤ Tcard := by
    rw [hTcard]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  set C : ℝ := Real.sqrt Tcard with hC
  have hC_nn : 0 ≤ C := by rw [hC]; exact Real.sqrt_nonneg _
  set sK : ℝ := Real.sqrt K with hsK
  have hsK_nn : 0 ≤ sK := by rw [hsK]; exact Real.sqrt_nonneg _
  set PΛ : ℝ := ∏ j ∈ Finset.univ.erase i₀, Λ j with hPΛ
  have hPΛ_nn : 0 ≤ PΛ := Finset.prod_nonneg (fun j _ => hΛ j)
  set D : ℝ := C * sK * PΛ with hD
  have hD_nn : 0 ≤ D := by rw [hD]; exact mul_nonneg (mul_nonneg hC_nn hsK_nn) hPΛ_nn
  have hC2 : C ^ 2 = Tcard := by rw [hC]; exact Real.sq_sqrt hTcard_nn
  have hsK2 : sK ^ 2 = K := by rw [hsK]; exact Real.sq_sqrt hK
  have hD2 : D ^ 2 = Tcard * K * PΛ ^ 2 := by
    rw [hD, mul_pow, mul_pow, hC2, hsK2]
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 ((∑ m, p m) + k) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m,
            p m) k P).toSection x) ≤
        D ^ 2 * ∑ i ∈ Finset.range (k + 1),
          riemannianFiberNormSq (I := I) (M := M) g 0 (p i₀ + i) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
              (c i₀)).toSection x) := by
    intro x
    set Jet0 : ℝ := ∑ i ∈ Finset.range (k + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 (p i₀ + i) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
            (c i₀)).toSection x) with hJet0
    have hJet0_nn : 0 ≤ Jet0 :=
      Finset.sum_nonneg (fun i _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 _ x _)
    refine le_trans (hP x) ?_
    have hterm : ∀ k' ∈ Finset.range (k + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple n k',
        ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 (p m + e m) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m) (e m)
                  (c m)).toSection x)
          ≤ PΛ ^ 2 * Jet0 := by
      intro k' hk' e he
      have hk'_le : k' ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk'
      have hsum_e : ∑ i, e i = k' := Finset.Nat.mem_antidiagonalTuple.mp he
      have he_le : ∀ m, e m ≤ k := by
        intro m
        have hsm : e m ≤ ∑ i, e i :=
          Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [hsum_e] at hsm
        exact le_trans hsm hk'_le
      set f : Fin n → ℝ := fun m =>
        riemannianFiberNormSq (I := I) (M := M) g 0 (p m + e m) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m) (e m)
              (c m)).toSection x) with hf
      have hf_nn : ∀ m, 0 ≤ f m := fun m =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 _ x _
      have herase : ∏ m ∈ Finset.univ.erase i₀, f m ≤
          ∏ m ∈ Finset.univ.erase i₀, (Λ m) ^ 2 :=
        Finset.prod_le_prod₀ (fun m _ => hf_nn m) (fun m _ => hjet m x (e m) (he_le m))
      have hsplit : ∏ m : Fin n, f m = f i₀ * ∏ m ∈ Finset.univ.erase i₀, f m :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)).symm
      have hprod_erase_nn : 0 ≤ ∏ m ∈ Finset.univ.erase i₀, f m :=
        Finset.prod_nonneg (fun m _ => hf_nn m)
      have hprodΛ_eq : ∏ m ∈ Finset.univ.erase i₀, (Λ m) ^ 2 = PΛ ^ 2 := by
        rw [Finset.prod_pow, ← hPΛ]
      have hfi0 : f i₀ ≤ Jet0 := by
        have hmem : e i₀ ∈ Finset.range (k + 1) :=
          Finset.mem_range.mpr (by have := he_le i₀; omega)
        have hss := Finset.single_le_sum
          (f := fun i => riemannianFiberNormSq (I := I) (M := M) g 0 (p i₀ + i) x
            ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
              (c i₀)).toSection x))
          (fun i _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 _ x _) hmem
        rw [← hJet0] at hss
        simpa [hf] using hss
      calc ∏ m : Fin n, f m
          = f i₀ * ∏ m ∈ Finset.univ.erase i₀, f m := hsplit
        _ ≤ Jet0 * PΛ ^ 2 := by
            apply mul_le_mul hfi0 _ hprod_erase_nn hJet0_nn
            rw [← hprodΛ_eq]; exact herase
        _ = PΛ ^ 2 * Jet0 := by ring
    have hinner : ∀ k' ∈ Finset.range (k + 1),
        (∑ _e ∈ Finset.Nat.antidiagonalTuple n k', PΛ ^ 2 * Jet0)
          = ((Finset.Nat.antidiagonalTuple n k').card : ℝ) * (PΛ ^ 2 * Jet0) := by
      intro k' _; rw [Finset.sum_const, nsmul_eq_mul]
    calc K * ∑ k' ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k',
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g 0 (p m + e m) x
                      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m)
                        (e m) (c m)).toSection x)
        ≤ K * ∑ k' ∈ Finset.range (k + 1),
              ∑ _e ∈ Finset.Nat.antidiagonalTuple n k', PΛ ^ 2 * Jet0 := by
          apply mul_le_mul_of_nonneg_left _ hK
          apply Finset.sum_le_sum
          intro k' hk'
          apply Finset.sum_le_sum
          intro e he
          exact hterm k' hk' e he
      _ = K * (Tcard * (PΛ ^ 2 * Jet0)) := by
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← hTcard]
      _ = D ^ 2 * Jet0 := by rw [hD2]; ring
  have hpack : ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m, p m) k P‖ ≤
      D * ∑ i ∈ Finset.range (k + 1),
        ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i (c i₀)‖ :=
    tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g (k + 1)
      (fun i => p i₀ + i)
      (fun i => DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i (c i₀))
      (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m,
        p m) k P) D hD_nn hpt
  rw [Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M)
        (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m,
          p m) k P)] at hpack
  have hsum0_eq : (∑ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i (c i₀)‖) =
      ∑ i ∈ Finset.range (k + 1),
        Integral.L2.tensorL2Norm (I := I) g 0 (p i₀ + i)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
            (c i₀)).toFun :=
    Finset.sum_congr rfl (fun i _ => Integral.L2.SmoothCcTensor.norm_def (I := I) (M := M) _)
  rw [hsum0_eq] at hpack
  calc Integral.L2.tensorL2Norm (I := I) g 0 ((∑ m, p m) + k)
          (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (∑ m, p m) k P).toFun
      ≤ D * ∑ i ∈ Finset.range (k + 1),
            Integral.L2.tensorL2Norm (I := I) g 0 (p i₀ + i)
              (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
                (c i₀)).toFun := hpack
    _ = (C * sK) * ((∏ j ∈ Finset.univ.erase i₀, Λ j) *
              ∑ i ∈ Finset.range (k + 1),
                Integral.L2.tensorL2Norm (I := I) g 0 (p i₀ + i)
                  (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p i₀) i
                    (c i₀)).toFun) := by
          rw [hD, hPΛ]; ring
    _ ≤ (C * sK) * ∑ m : Fin n,
            (∏ j ∈ Finset.univ.erase m, Λ j) *
              ∑ i ∈ Finset.range (k + 1),
                Integral.L2.tensorL2Norm (I := I) g 0 (p m + i)
                  (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m) i
                    (c m)).toFun := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC_nn hsK_nn)
          exact Finset.single_le_sum
            (f := fun m : Fin n => (∏ j ∈ Finset.univ.erase m, Λ j) *
                ∑ i ∈ Finset.range (k + 1),
                  Integral.L2.tensorL2Norm (I := I) g 0 (p m + i)
                    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 (p m) i
                      (c m)).toFun)
            (fun m _ => mul_nonneg (Finset.prod_nonneg (fun j _ => hΛ j))
              (Finset.sum_nonneg (fun i _ =>
                Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 _ _)))
            (Finset.mem_univ i₀)

private theorem l2jet_logConvex_iteratedCovGrad
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (u : Integral.L2.SmoothCcTensor g 0 s) (i : ℕ),
        (Integral.L2.tensorL2Norm (I := I) g 0 (s + (i + 1))
            (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s
              (i + 1) u).toFun) ^ 2 ≤
          K * Integral.L2.tensorL2Norm (I := I) g 0 (s + i)
                (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s i u).toFun *
            Integral.L2.tensorL2Norm (I := I) g 0 (s + (i + 2))
              (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s
                (i + 2) u).toFun := by
  classical
  let K := (Module.finrank ℝ E : ℝ)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Nat.pos_of_ne_zero (NeZero.ne _))
  refine ⟨K, hK1, fun u i => ?_⟩
  let S := iteratedCovGrad g 0 s i u
  have h := covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor g (s + i) S
  have htrace := rawConnLap_norm_le_finrank_mul_secondCovGrad g (s + i) S
  refine h.trans ((mul_le_mul_of_nonneg_right htrace
    (Integral.L2.tensorL2Norm_nonneg g 0 (s + i) S.toFun)).trans ?_)
  exact le_of_eq (mul_right_comm K _ _)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem l2Norm_le_sup_mul_sqrt_vol
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (u : Integral.L2.SmoothCcTensor g 0 s) (Λ₀ : ℝ) (hΛ₀ : 0 ≤ Λ₀)
    (hsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s x (u.toSection x) ≤ Λ₀ ^ 2) :
    Integral.L2.tensorL2Norm (I := I) g 0 s u.toFun ≤
      Λ₀ * Real.sqrt
        ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) Set.univ).toReal
        := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hΛ₀ (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [← Integral.L2.SmoothCcTensor.norm_def]
  exact DifferentialGeometry.Analysis.Sobolev.norm_le_of_pointwise_fiberNormSq_bound_rs g 0 s u _ hsup

private theorem l2Interp_pow_iteratedCovGrad
    (g : SmoothRiemannianMetric I M) (s k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Integral.L2.SmoothCcTensor g 0 s) (Λ₀ : ℝ), 0 ≤ Λ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s x (u.toSection x) ≤ Λ₀ ^ 2) →
        ∀ j : ℕ, 0 < j → j < k →
          (Integral.L2.tensorL2Norm (I := I) g 0 (s + j)
              (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 s j u).toFun) ^ k ≤
            C ^ k * Λ₀ ^ (k - j) *
              (Integral.L2.tensorL2Norm (I := I) g 0 (s + k)
                  (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s k u).toFun) ^ j := by
  classical
  obtain ⟨K, hK1, hlc⟩ := l2jet_logConvex_iteratedCovGrad (I := I) (M := M) g s
  set V : ℝ := Real.sqrt
    ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) Set.univ).toReal with hV
  have hVnn : 0 ≤ V := Real.sqrt_nonneg _
  have hmax1 : (1 : ℝ) ≤ max 1 V := le_max_left _ _
  have hmaxV : V ≤ max 1 V := le_max_right _ _
  have hmax_nn : 0 ≤ max 1 V := le_trans zero_le_one hmax1
  set C : ℝ := K ^ (k ^ 2) * max 1 V with hC
  have hC_nn : 0 ≤ C := by
    have hKnn : 0 ≤ K := le_trans zero_le_one hK1
    rw [hC]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro u Λ₀ hΛ₀ hsup j hj0 hjk
  set a : ℕ → ℝ := fun i =>
    Integral.L2.tensorL2Norm (I := I) g 0 (s + i)
      (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s i u).toFun with ha_def
  have ha_nn : ∀ i, 0 ≤ a i := fun i =>
    Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (s + i) _
  have ha_lc : ∀ i, (a (i + 1)) ^ 2 ≤ K * a i * a (i + 2) := fun i => hlc u i
  have hpow : (a j) ^ k ≤ K ^ (k ^ 3) * (a 0) ^ (k - j) * (a k) ^ j :=
    DifferentialGeometry.Analysis.Convex.discrete_log_convex_power_interpolation
      a ha_nn K hK1 j k (fun i _ => ha_lc i) hj0 hjk
  have ha0_eq : a 0 = Integral.L2.tensorL2Norm (I := I) g 0 s u.toFun := by
    rw [ha_def]
    simp only [Nat.add_zero]
    rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero (I := I) g 0 s u]
  have ha0_le : a 0 ≤ Λ₀ * V := by
    rw [ha0_eq, hV]
    exact l2Norm_le_sup_mul_sqrt_vol (I := I) (M := M) g s u Λ₀ hΛ₀ hsup
  have ha0_pow : (a 0) ^ (k - j) ≤ (Λ₀ * V) ^ (k - j) :=
    pow_le_pow_left₀ (ha_nn 0) ha0_le (k - j)
  have hΛ₀V_nn : 0 ≤ Λ₀ * V := mul_nonneg hΛ₀ hVnn
  have hak_pow_nn : 0 ≤ (a k) ^ j := pow_nonneg (ha_nn k) j
  have hKpow_nn : 0 ≤ K ^ (k ^ 3) := pow_nonneg (le_trans zero_le_one hK1) _
  have hKV_le_Ck : K ^ (k ^ 3) * V ^ (k - j) ≤ C ^ k := by
    have hVpow : V ^ (k - j) ≤ (max 1 V) ^ k := by
      calc V ^ (k - j) ≤ (max 1 V) ^ (k - j) := pow_le_pow_left₀ hVnn hmaxV (k - j)
        _ ≤ (max 1 V) ^ k := pow_le_pow_right₀ hmax1 (by omega)
    have hexp : k ^ 2 * k = k ^ 3 := by ring
    have hCk : C ^ k = K ^ (k ^ 3) * (max 1 V) ^ k := by
      rw [hC, mul_pow, ← pow_mul, hexp]
    rw [hCk]
    apply mul_le_mul_of_nonneg_left hVpow hKpow_nn
  calc (a j) ^ k ≤ K ^ (k ^ 3) * (a 0) ^ (k - j) * (a k) ^ j := hpow
    _ ≤ K ^ (k ^ 3) * (Λ₀ * V) ^ (k - j) * (a k) ^ j := by
        apply mul_le_mul_of_nonneg_right _ hak_pow_nn
        apply mul_le_mul_of_nonneg_left ha0_pow hKpow_nn
    _ = (K ^ (k ^ 3) * V ^ (k - j)) * Λ₀ ^ (k - j) * (a k) ^ j := by
        rw [mul_pow]; ring
    _ ≤ C ^ k * Λ₀ ^ (k - j) * (a k) ^ j := by
        apply mul_le_mul_of_nonneg_right _ hak_pow_nn
        apply mul_le_mul_of_nonneg_right hKV_le_Ck (by positivity)

theorem exists_gagliardoNirenberg_iteratedCovGrad_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Integral.L2.SmoothCcTensor g 0 s) (Λ₀ : ℝ), 0 ≤ Λ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s x (u.toSection x) ≤ Λ₀ ^ 2) →
        ∀ j : ℕ, 0 < j → j < k →
          Integral.L2.tensorL2Norm (I := I) g 0 (s + j)
              (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s j u).toFun ≤
            C * Λ₀ ^ (1 - (j : ℝ) / k) *
              (Integral.L2.tensorL2Norm (I := I) g 0 (s + k)
                  (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s k u).toFun) ^ ((j : ℝ) / k) := by
  obtain ⟨C, hC0, hC⟩ := l2Interp_pow_iteratedCovGrad (I := I) (M := M) g s k hk
  refine ⟨C, hC0, ?_⟩
  intro u Λ₀ hΛ₀ hsup j hj0 hjk
  have hk0 : (k : ℕ) ≠ 0 := by omega
  set aj : ℝ := Integral.L2.tensorL2Norm (I := I) g 0 (s + j)
    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s j u).toFun with haj_def
  set ak : ℝ := Integral.L2.tensorL2Norm (I := I) g 0 (s + k)
    (DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s k u).toFun with hak_def
  have haj_nn : 0 ≤ aj :=
    Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (s + j) _
  have hak_nn : 0 ≤ ak :=
    Integral.L2.tensorL2Norm_nonneg (I := I) (M := M) g 0 (s + k) _
  have hpow : aj ^ k ≤ C ^ k * Λ₀ ^ (k - j) * ak ^ j := hC u Λ₀ hΛ₀ hsup j hj0 hjk
  have hmono : (aj ^ k) ^ ((k : ℝ)⁻¹) ≤ (C ^ k * Λ₀ ^ (k - j) * ak ^ j) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  rw [Real.pow_rpow_inv_natCast haj_nn hk0] at hmono
  have hcast_sub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hjk)]
  have hexp1 : ((k : ℝ) - (j : ℝ)) * (k : ℝ)⁻¹ = 1 - (j : ℝ) / k := by
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    field_simp
  have hrhs : (C ^ k * Λ₀ ^ (k - j) * ak ^ j) ^ ((k : ℝ)⁻¹) =
      C * Λ₀ ^ (1 - (j : ℝ) / k) * ak ^ ((j : ℝ) / k) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    rw [Real.pow_rpow_inv_natCast hC0 hk0]
    congr 1
    · rw [← Real.rpow_natCast Λ₀ (k - j), ← Real.rpow_mul hΛ₀, hcast_sub, hexp1]
    · rw [← Real.rpow_natCast ak j, ← Real.rpow_mul hak_nn, div_eq_mul_inv]
  rw [hrhs] at hmono
  exact hmono

end DifferentialGeometry.Analysis.Sobolev.Tensor
