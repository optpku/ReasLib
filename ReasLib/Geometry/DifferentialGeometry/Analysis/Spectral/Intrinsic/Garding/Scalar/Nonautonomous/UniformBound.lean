/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.FluxJetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.Parametric
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.GalerkinPairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem appRS_jet_bdd
    (q : SmoothRiemannianMetric I M) {alpha : Type*} {p a b : ℕ}
    (Phi : alpha → SmoothCcTensor q a b) (W : alpha → SmoothCcTensor q p a)
    (A : Set alpha) (BPhi BW : ℕ → ℝ)
    (hBPhi : ∀ i, 0 ≤ BPhi i) (hBW : ∀ i, 0 ≤ BW i)
    (hPhi : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q a (b + i) x
        ((iteratedCovGrad (I := I) q a b i (Phi t)).toSection x) ≤ BPhi i)
    (hW : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q p (a + i) x
        ((iteratedCovGrad (I := I) q p a i (W t)).toSection x) ≤ BW i) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) q p (b + i) x
          ((iteratedCovGrad (I := I) q p b i
            (ccOperatorFieldComp (I := I) (M := M) q p a b (Phi t) (W t))).toSection x) ≤ D i := by
  classical
  let D : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j *
    ∑ i ∈ Finset.range (j + 1), BPhi i *
      ∑ l ∈ Finset.range (j + 1 - i), BW l
  refine ⟨D, fun j => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) j)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hBPhi i)
      (Finset.sum_nonneg fun l _ => hBW l)), ?_⟩
  intro j t ht x
  refine (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    (I := I) (M := M) q j p a b (Phi t) (W t) x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) j)
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hleft := hPhi i t ht x
  have hright :
      (∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) q p (a + l) x
          ((iteratedCovGrad (I := I) q p a l (W t)).toSection x)) ≤
        ∑ l ∈ Finset.range (j + 1 - i), BW l := by
    exact Finset.sum_le_sum (fun l _ => hW l t ht x)
  exact mul_le_mul hleft hright
    (Finset.sum_nonneg fun l _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) q p (a + l) x _)
    (hBPhi i)

private lemma grid_mono {a b : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) (i : ℕ) :
    DifferentialGeometry.Combinatorics.antidiagonalTupleGrid a i ≤
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid b i := by
  classical
  rw [DifferentialGeometry.Combinatorics.antidiagonalTupleGrid,
    DifferentialGeometry.Combinatorics.antidiagonalTupleGrid]
  refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun e _ => ?_))
  exact Finset.prod_le_prod₀ (fun m _ => ha (e m)) (fun m _ => hab (e m))

omit [SigmaCompactSpace M] in
private theorem flux_jet_of_bdd
    (q : SmoothRiemannianMetric I M) {alpha : Type*}
    (h : alpha → SmoothRiemannianMetric I M)
    (P : alpha → SmoothCcTensor q 0 2) (A : Set alpha)
    (J : ℕ → ℝ) (hJ_nn : ∀ i, 0 ≤ J i)
    (htie : ∀ t, t ∈ A → ∀ y v w,
      (h t).inner y v w = q.inner y v w +
        ccTensorBilinSymm (I := I) q (P t) y v w)
    (hsmall : ∀ t, t ∈ A →
      metricCauchySchwarzBound (I := I) q (ccTensorBilinSymm (I := I) q (P t)) (1 / 4 : ℝ))
    (hP : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 0 (2 + i) x
        ((iteratedCovGrad (I := I) q 0 2 i (P t)).toSection x) ≤ J i) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) q 1 (1 + i) x
          ((iteratedCovGrad (I := I) q 1 1 i
            (scalarFluxCoeff (I := I) q (h t))).toSection x) ≤ B i := by
  obtain ⟨C, hC_nn, hC⟩ :=
    scalarFlux_jet_grid (I := I) (M := M) q (by norm_num : (1 / 2 : ℝ) < 1)
  let B : ℕ → ℝ := fun i => C i *
    DifferentialGeometry.Combinatorics.antidiagonalTupleGrid J i
  refine ⟨B, fun i => mul_nonneg (hC_nn i)
    (DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_nonneg J hJ_nn i), ?_⟩
  intro i t ht x
  have hlocal := hC (h t) (P t) (htie t ht)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (hsmall t ht) i x
  have hgrid :
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid
          (fun j => riemannianFiberNormSq (I := I) (M := M) q 0 (2 + j) x
            ((iteratedCovGrad (I := I) q 0 2 j (P t)).toSection x)) i ≤
        DifferentialGeometry.Combinatorics.antidiagonalTupleGrid J i := by
    exact grid_mono
      (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) q 0 (2 + j) x _)
      (fun j => hP j t ht x) i
  exact hlocal.trans (mul_le_mul_of_nonneg_left hgrid (hC_nn i))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem fluxDiv_jet_bdd
    (q : SmoothRiemannianMetric I M) {α : Type*}
    (C : α → SmoothCcTensor q 1 1) (A : Set α)
    (B : ℕ → ℝ) (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (1 + i) x
        ((iteratedCovGrad (I := I) q 1 1 i (C t)).toSection x) ≤ B i) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) q 1 (0 + i) x
          ((iteratedCovGrad (I := I) q 1 0 i
            (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
              (pureTrace q q 0)
              (covGrad (I := I) (M := M) q 1 1 (C t)))).toSection x) ≤ D i := by
  obtain ⟨F, hF_nn, hF⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_bound q 2 0
    (pureTrace q q 0)
  let Q : α → SmoothCcTensor q 2 0 := fun _ =>
    pureTrace q q 0
  let W : α → SmoothCcTensor q 1 2 := fun t =>
    covGrad (I := I) (M := M) q 1 1 (C t)
  have hQ : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
        ((iteratedCovGrad (I := I) q 2 0 i (Q t)).toSection x) ≤ F i := by
    intro i t ht x
    simpa only [Q] using hF i x
  have hW : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (2 + i) x
        ((iteratedCovGrad (I := I) q 1 2 i (W t)).toSection x) ≤ B (i + 1) := by
    intro i t ht x
    simp only [W]
    rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M)]
    exact hB (i + 1) t ht x
  obtain ⟨D, hD_nn, hD⟩ := appRS_jet_bdd (I := I) (M := M) q Q W A F
    (fun i => B (i + 1)) hF_nn (fun i => hB_nn (i + 1)) hQ hW
  refine ⟨D, hD_nn, fun i t ht x => ?_⟩
  simpa only [Q, W] using hD i t ht x

omit [SigmaCompactSpace M] in
private theorem traceCast_jet_bdd
    (q : SmoothRiemannianMetric I M) {alpha : Type*}
    (h : alpha → SmoothRiemannianMetric I M) (A : Set alpha)
    (B : ℕ → ℝ) (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (1 + i) x
        ((iteratedCovGrad (I := I) q 1 1 i
          (scalarFluxCoeff (I := I) q (h t))).toSection x) ≤ B i) :
    ∃ R D : ℕ → ℝ, (∀ i, 0 ≤ R i) ∧ (∀ i, 0 ≤ D i) ∧
      (∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
          ((iteratedCovGrad (I := I) q 2 0 i
            (scalarTraceCoeff (I := I) q (h t))).toSection x) ≤ R i) ∧
      ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
          ((iteratedCovGrad (I := I) q 2 0 i
            (traceCast (I := I) q (h t))).toSection x) ≤ D i := by
  classical
  obtain ⟨F, hF_nn, hF⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_bound q 2 0
    (pureTrace q q 0)
  let Q : alpha → SmoothCcTensor q 2 0 := fun _ =>
    pureTrace q q 0
  let S : alpha → SmoothCcTensor q 2 2 := fun t =>
    slotExtend (I := I) (M := M) q 1 1
      (scalarFluxCoeff (I := I) q (h t))
  let BS : ℕ → ℝ := fun i => (Module.finrank ℝ E : ℝ) * B i
  have hQ : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
        ((iteratedCovGrad (I := I) q 2 0 i (Q t)).toSection x) ≤ F i := by
    intro i t ht x
    simpa only [Q] using hF i x
  have hBS_nn : ∀ i, 0 ≤ BS i := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (hB_nn i)
  have hS : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 2 (2 + i) x
        ((iteratedCovGrad (I := I) q 2 2 i (S t)).toSection x) ≤ BS i := by
    intro i t ht x
    simpa only [S, BS] using
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) q 1 1
        (scalarFluxCoeff (I := I) q (h t)) i x).trans
          (mul_le_mul_of_nonneg_left (hB i t ht x) (Nat.cast_nonneg _))
  obtain ⟨R, hR_nn, hR⟩ := appRS_jet_bdd (I := I) (M := M) q Q S A F BS
    hF_nn hBS_nn hQ hS
  let D : ℕ → ℝ := fun i => 2 * R i + 2 * F i
  have hscalar : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
          ((iteratedCovGrad (I := I) q 2 0 i
            (scalarTraceCoeff (I := I) q (h t))).toSection x) ≤ R i := by
    intro i t ht x
    simpa only [Q, S, scalar_trace_factor] using hR i t ht x
  refine ⟨R, D, hR_nn, fun i => add_nonneg (mul_nonneg (by norm_num) (hR_nn i))
    (mul_nonneg (by norm_num) (hF_nn i)), hscalar, ?_⟩
  intro i t ht x
  have hcast : traceCast (I := I) q (h t) =
      scalarTraceCoeff (I := I) q (h t) +
        pureTrace q q 0 := by
    rw [scalarTraceCoeff]
    abel
  rw [hcast, iteratedCovGrad_add]
  have hsplit :
      ((iteratedCovGrad (I := I) q 2 0 i
          (scalarTraceCoeff (I := I) q (h t)) +
        iteratedCovGrad (I := I) q 2 0 i
          (pureTrace q q 0)).toSection x) =
        (iteratedCovGrad (I := I) q 2 0 i
          (scalarTraceCoeff (I := I) q (h t))).toSection x +
        (iteratedCovGrad (I := I) q 2 0 i
          (pureTrace q q 0)).toSection x := by
    rw [SmoothCcTensor.toSection_add]
    rfl
  rw [hsplit]
  exact (riemannianFiberNormSq_add_le (I := I) (M := M) q 2 (0 + i) x _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hscalar i t ht x) (by norm_num))
      (mul_le_mul_of_nonneg_left (hF i x) (by norm_num)))

omit [SigmaCompactSpace M] in
/-- A single bound on the variation of the metric controls the flux,
second-order coefficient and connection term throughout a family. -/
theorem scalarLapDiff_jet_bounds
    (q : SmoothRiemannianMetric I M) {α : Type*}
    (gm : α → SmoothRiemannianMetric I M) (A : Set α)
    (J : ℕ → ℝ) (hJ_nn : ∀ i, 0 ≤ J i)
    (hdata : ∀ t ∈ A,
      metricCauchySchwarzBound q
        (ccTensorBilinSymm q (metricDifferenceCcTensor q (gm t))) (1 / 4) ∧
      ∀ i x, riemannianFiberNormSq q 0 (2 + i) x
        ((iteratedCovGrad q 0 2 i (metricDifferenceCcTensor q (gm t))).toSection x) ≤ J i) :
    ∃ BF B₂ B₁ : ℕ → ℝ, (∀ i, 0 ≤ BF i) ∧ (∀ i, 0 ≤ B₂ i) ∧ (∀ i, 0 ≤ B₁ i) ∧
      (∀ i t, t ∈ A → ∀ x, riemannianFiberNormSq q 1 (1 + i) x
        ((iteratedCovGrad q 1 1 i (scalarFluxCoeff q (gm t))).toSection x) ≤ BF i) ∧
      (∀ i t, t ∈ A → ∀ x, riemannianFiberNormSq q 2 (0 + i) x
        ((iteratedCovGrad q 2 0 i (scalarTraceCoeff q (gm t))).toSection x) ≤ B₂ i) ∧
      ∀ i t, t ∈ A → ∀ x, riemannianFiberNormSq q 1 (0 + i) x
        ((iteratedCovGrad q 1 0 i (connTraceCoeff q (gm t))).toSection x) ≤ B₁ i := by
  let P : α → SmoothCcTensor q 0 2 := fun t => metricDifferenceCcTensor q (gm t)
  have htie : ∀ s, s ∈ A → ∀ y v w,
      (gm s).inner y v w = q.inner y v w +
        ccTensorBilinSymm q (P s) y v w := by
    intro s hs y v w
    simp only [P]
    rw [metricDifference_bilin]
    ring
  have hsmall : ∀ s, s ∈ A →
      metricCauchySchwarzBound q
        (ccTensorBilinSymm q (P s)) (1 / 4 : ℝ) := by
    intro s hs
    exact (hdata s hs).1
  have hP : ∀ i s, s ∈ A → ∀ x : M,
      riemannianFiberNormSq q 0 (2 + i) x
        ((iteratedCovGrad q 0 2 i (P s)).toSection x) ≤ J i := by
    intro i s hs x
    exact (hdata s hs).2 i x
  obtain ⟨BF, hBF_nn, hBF⟩ := flux_jet_of_bdd
    q gm P A J hJ_nn htie hsmall hP
  obtain ⟨B₂, BT, hB₂_nn, hBT_nn, hB₂, hBT⟩ :=
    traceCast_jet_bdd q gm A BF hBF_nn hBF
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      q (by norm_num : (1 / 2 : ℝ) < 1)
  let BC : ℕ → ℝ := fun j => CA j *
    ∑ k ∈ Finset.range (j + 2),
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid J k
  have hBC_nn : ∀ j, 0 ≤ BC j := fun j =>
    mul_nonneg (hCA_nn j) (Finset.sum_nonneg fun k _ =>
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_nonneg J hJ_nn k)
  have hconn : ∀ j s, s ∈ A → ∀ x : M,
      riemannianFiberNormSq q 1 (2 + j) x
        ((iteratedCovGrad q 1 2 j
          (connectionDifferenceSection (gm s) q)).toSection x) ≤ BC j := by
    intro j s hs x
    have hraw := hCA (gm s) (P s) (htie s hs)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (hsmall s hs) j x
    refine hraw.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCA_nn j)
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact grid_mono
      (fun i => riemannianFiberNormSq_nonneg q 0 (2 + i) x _)
      (fun i => hP i s hs x) k
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := appRS_jet_bdd q (fun s => traceCast q (gm s))
    (fun s => connectionDifferenceSection (gm s) q) A BT BC hBT_nn hBC_nn hBT hconn
  exact ⟨BF, B₂, B₁, hBF_nn, hB₂_nn, hB₁_nn, hBF, hB₂, hB₁⟩

omit [SigmaCompactSpace M] in
theorem lapCoeff_slab
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∃ B₂ B₁ : ℕ → ℝ,
        (∀ i, 0 ≤ B₂ i) ∧ (∀ i, 0 ≤ B₁ i) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ((T : ℝ) - s ∈ D.regular) ∧
          (∀ i x,
            riemannianFiberNormSq (I := I) (M := M)
                (g_fam (T : ℝ)) 2 (0 + i) x
              ((iteratedCovGrad (I := I) (g_fam (T : ℝ)) 2 0 i
                (scalarTraceCoeff (I := I) (g_fam (T : ℝ))
                  (g_fam ((T : ℝ) - s)))).toSection x) ≤ B₂ i) ∧
          ∀ i x,
            riemannianFiberNormSq (I := I) (M := M)
                (g_fam (T : ℝ)) 1 (0 + i) x
              ((iteratedCovGrad (I := I) (g_fam (T : ℝ)) 1 0 i
                (connTraceCoeff (I := I) (g_fam (T : ℝ))
                  (g_fam ((T : ℝ) - s)))).toSection x) ≤ B₁ i := by
  classical
  obtain ⟨tau, htau, htau_one, J, hJ_nn, hdata⟩ :=
    metricDifference_slab (I := I) (M := M) g_fam hG T
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let A : Set ℝ := Set.Icc (0 : ℝ) tau
  let gm : ℝ → SmoothRiemannianMetric I M := fun s => g_fam ((T : ℝ) - s)
  obtain ⟨_, B₂, B₁, _, hB₂_nn, hB₁_nn, _, hB₂, hB₁⟩ :=
    scalarLapDiff_jet_bounds q gm A J hJ_nn (fun s hs => (hdata s hs).2)
  exact ⟨tau, htau, htau_one, B₂, B₁, hB₂_nn, hB₁_nn, fun s hs =>
    ⟨(hdata s hs).1, fun i => hB₂ i s hs, fun i => hB₁ i s hs⟩⟩

/-- The Galerkin estimate depends only on the common jet bounds. In particular,
the same constant works for every parameter and every finite mode set. -/
theorem scalarLapDiff_galerkin_uniform
    (q : SmoothRiemannianMetric I M) {α : Type*}
    (gm : α → SmoothRiemannianMetric I M) (A : Set α)
    (J : ℕ → ℝ) (hJ_nn : ∀ i, 0 ≤ J i)
    (hdata : ∀ t ∈ A,
      metricCauchySchwarzBound q
        (ccTensorBilinSymm q (metricDifferenceCcTensor q (gm t))) (1 / 4) ∧
      ∀ i x, riemannianFiberNormSq q 0 (2 + i) x
        ((iteratedCovGrad q 0 2 i (metricDifferenceCcTensor q (gm t))).toSection x) ≤ J i) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ A,
      ∀ (S : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx q 0 0))
        (v : TensorHs q 0 0 0) (hv : (Function.support v.coeff).Finite), hv.toFinset ⊆ S →
        2 * ∑ i ∈ S, tensorSobolevWeight i (n : ℝ) *
          (v.coeff i * tensorL2Coeff (tensorResolventL2_isCompactOperator q 0 0)
            (SmoothCcTensor.toL2 (scalarLapDiffCc q (gm t) (tensorHsSmoothRepr v hv))) i) ≤
          (5 / 3 : ℝ) * (∑ i ∈ S, tensorSobolevWeight i ((n + 1 : ℕ) : ℝ) * (v.coeff i) ^ 2) +
            D * ∑ i ∈ S, tensorSobolevWeight i (n : ℝ) * (v.coeff i) ^ 2 := by
  obtain ⟨B, _, L, hB, _, hL, hb, _, hl⟩ := scalarLapDiff_jet_bounds q gm A J hJ_nn hdata
  obtain ⟨R, hR, hr⟩ := fluxDiv_jet_bdd q (fun t => scalarFluxCoeff q (gm t)) A B hB hb
  let F := fun i => 2 * R i + 2 * L i
  have hF : ∀ i, 0 ≤ F i := fun i => add_nonneg (mul_nonneg (by norm_num) (hR i))
    (mul_nonneg (by norm_num) (hL i))
  have hf : ∀ i t, t ∈ A → ∀ x, riemannianFiberNormSq q 1 (0 + i) x
      ((iteratedCovGrad q 1 0 i (scalarLapDiffDrift q (gm t))).toSection x) ≤ F i := by
    intro i t ht x
    rw [scalarLapDiffDrift, iteratedCovGrad_add, SmoothCcTensor.toSection_add]
    exact (riemannianFiberNormSq_add_le q 1 (0 + i) x _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hr i t ht x) (by norm_num))
        (mul_le_mul_of_nonneg_left (hl i t ht x) (by norm_num)))
  obtain ⟨C, hC, hcomm⟩ := metricSlotPairing_commutator q 0 n gm A
    (fun t => scalarLapDiffCc q (gm t)) (fun t => scalarLapDiffDrift q (gm t))
    (fun t _ => scalarLapDiffCc_divergence q (gm t)) B F hB hF
    (by simpa only [scalarFlux_eq_slot] using hb) hf
  obtain ⟨D, hD, hfinite⟩ := finite_cc_energy_le q 0 n
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) hC (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [show 2 * ((1 : ℝ) / 3 + 1 / 2) = 5 / 3 by norm_num] at hfinite
  refine ⟨D, hD, fun t ht S v hv hsub => hfinite S v hv hsub _ ?_⟩
  have hp := metricSlotPairing_le q (gm t)
    (ccTensorBilinSymm q (metricDifferenceCcTensor q (gm t)))
    (fun y v w => by rw [metricDifference_bilin]; ring)
    (by norm_num : (1 / 4 : ℝ) < 1) (by norm_num) (hdata t ht).1 0 n (tensorHsSmoothRepr v hv)
  rw [show ((1 : ℝ) / 4) / (1 - 1 / 4) = 1 / 3 by norm_num] at hp
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (hcomm t ht _))).trans
    (add_le_add_left hp _)

theorem cc_a2_uniform
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ n : ℕ, ∃ Cmid : ℝ, 0 ≤ Cmid ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ∀ (F : Finset
              (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
                (I := I) (M := M) (g_fam (T : ℝ)) 0 0))
            (v : TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0 0)
            (hv : (Function.support v.coeff).Finite),
            hv.toFinset ⊆ F →
              2 * ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                    (v.coeff i *
                      tensorL2Coeff (I := I) (M := M)
                        (tensorResolventL2_isCompactOperator
                          (I := I) (M := M) (g_fam (T : ℝ)) 0 0)
                        (SmoothCcTensor.toL2
                          (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                            (g_fam ((T : ℝ) - s))
                            (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                ((5 : ℝ) / 3) *
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i
                          ((n + 1 : ℕ) : ℝ) * (v.coeff i) ^ 2) +
                  Cmid *
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                        (v.coeff i) ^ 2) := by
  classical
  obtain ⟨tau, htau, htau_one, J, hJ, hdata⟩ := metricDifference_slab g_fam hG T
  exact ⟨tau, htau, htau_one, fun s hs => (hdata s hs).1,
    scalarLapDiff_galerkin_uniform (g_fam (T : ℝ)) (fun s => g_fam ((T : ℝ) - s))
      (Set.Icc (0 : ℝ) tau) J hJ (fun s hs => (hdata s hs).2)⟩

end DifferentialGeometry.Analysis.Spectral

end
