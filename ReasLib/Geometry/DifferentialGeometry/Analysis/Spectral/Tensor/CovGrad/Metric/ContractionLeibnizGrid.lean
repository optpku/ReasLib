/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Rank

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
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
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def gridWindowSum (κ : ℕ → ℕ → ℝ) (p r j : ℕ) : ℝ :=
  ∑ p' ∈ Finset.range (j + 1), ∑ r' ∈ Finset.range (j + 1), κ (p + p') (r + r')

theorem gridWindowSum_nonneg {κ : ℕ → ℕ → ℝ} (hκ : ∀ p r, 0 ≤ κ p r) (p r j : ℕ) :
    0 ≤ gridWindowSum κ p r j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hκ _ _

theorem gridWindowSum_zero (κ : ℕ → ℕ → ℝ) (p r : ℕ) :
    gridWindowSum κ p r 0 = κ p r := by
  simp [gridWindowSum]

theorem gridWindowSum_shift_le {κ : ℕ → ℕ → ℝ} (hκ : ∀ p r, 0 ≤ κ p r)
    (p r j dp dr : ℕ) (hdp : dp ≤ 1) (hdr : dr ≤ 1) :
    gridWindowSum κ (p + dp) (r + dr) j ≤ gridWindowSum κ p r (j + 1) := by
  classical
  unfold gridWindowSum
  rw [← Finset.sum_product', ← Finset.sum_product']
  set f : ℕ × ℕ → ℝ := fun b => κ (p + b.1) (r + b.2) with hf_def
  have hshift : ∑ b ∈ (Finset.range (j + 1) ×ˢ Finset.range (j + 1)),
        κ ((p + dp) + b.1) ((r + dr) + b.2) =
      ∑ b ∈ ((Finset.range (j + 1) ×ˢ Finset.range (j + 1)).image
        (fun b : ℕ × ℕ => (dp + b.1, dr + b.2))), f b := by
    rw [Finset.sum_image (by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [hf_def]
    congr 1 <;> omega
  rw [hshift]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hκ _ _)
  intro a ha
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at ha
  obtain ⟨b, ⟨hb1, hb2⟩, rfl⟩ := ha
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega⟩

structure DiffBilinOp (g : SmoothRiemannianMetric I M) (c : ℕ) where
  op : ∀ (p r : ℕ), SmoothCcTensor g c r → SmoothCcTensor g c (r + p)
  covGrad_op : ∀ (p r : ℕ) (W : SmoothCcTensor g c r),
    covGrad g c (r + p) (op p r W) =
      op (p + 1) r W +
        castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1)) (op p (r + 1) (covGrad g c r W))
  kappa : ℕ → ℕ → ℝ
  kappa_nonneg : ∀ p r, 0 ≤ kappa p r
  riemannianFiberNormSq_op_le : ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
    riemannianFiberNormSq (I := I) (M := M) g c (r + p) x ((op p r W).toSection x) ≤
      kappa p r * ∑ q ∈ Finset.range (p + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x)

namespace DiffBilinOp

variable {g : SmoothRiemannianMetric I M} {c : ℕ}

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
/-- The two covariant ranks evolve independently. This covers contractions
that preserve rank and operator fields that change it by a fixed amount. -/
theorem riemannianFiberNormSq_iteratedCovGrad_grid_at
    (source target : ℕ → ℕ)
    (hs : ∀ r, source r + 1 = source (r + 1))
    (ht : ∀ r, target r + 1 = target (r + 1))
    (op : ∀ p r : ℕ, SmoothCcTensor g c (source r) → SmoothCcTensor g c (target r + p))
    (hgrad : ∀ p r (W : SmoothCcTensor g c (source r)),
      covGrad g c (target r + p) (op p r W) =
        op (p + 1) r W +
          castCcTensorRank g c (by rw [← ht]; omega : target (r + 1) + p = target r + (p + 1))
            (op p (r + 1) (castCcTensorRank g c (hs r) (covGrad g c (source r) W))))
    (κ : ℕ → ℕ → ℝ) (hκ : ∀ p r, 0 ≤ κ p r) (x : M)
    (hbase : ∀ p r (W : SmoothCcTensor g c (source r)),
      riemannianFiberNormSq g c (target r + p) x ((op p r W).toSection x) ≤
        κ p r * ∑ q ∈ Finset.range (p + 1),
          riemannianFiberNormSq g c (source r + q) x
            ((iteratedCovGrad g c (source r) q W).toSection x)) (j : ℕ) :
    ∀ p r (W : SmoothCcTensor g c (source r)),
      riemannianFiberNormSq g c (target r + p + j) x
          ((iteratedCovGrad g c (target r + p) j (op p r W)).toSection x) ≤
        4 ^ j * gridWindowSum κ p r j * ∑ q ∈ Finset.range (p + j + 1),
          riemannianFiberNormSq g c (source r + q) x
            ((iteratedCovGrad g c (source r) q W).toSection x) := by
  induction j with
  | zero =>
      intro p r W
      simpa only [iteratedCovGrad_zero, pow_zero, one_mul, gridWindowSum_zero, Nat.add_zero]
        using hbase p r W
  | succ j ih =>
      intro p r W
      let V := castCcTensorRank g c (hs r) (covGrad g c (source r) W)
      let e (q : ℕ) := riemannianFiberNormSq g c (source r + q) x
        ((iteratedCovGrad g c (source r) q W).toSection x)
      have he (q : ℕ) : 0 ≤ e q := riemannianFiberNormSq_nonneg _ _ _ _ _
      let K := gridWindowSum κ p r (j + 1)
      let S := ∑ q ∈ Finset.range (p + (j + 1) + 1), e q
      have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => he q)
      have hA := ih (p + 1) r W
      have hB := ih p (r + 1) V
      rw [show p + 1 + j = p + (j + 1) by omega] at hA
      have hshift :
          (∑ q ∈ Finset.range (p + j + 1), riemannianFiberNormSq g c (source (r + 1) + q) x
            ((iteratedCovGrad g c (source (r + 1)) q V).toSection x)) ≤ S := by
        unfold V
        simp only [riemannianFiberNormSq_iteratedCovGrad_castCcTensorRank,
          riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs]
        unfold S
        rw [Finset.sum_range_succ' e (p + (j + 1))]
        exact le_add_of_nonneg_right (he 0)
      have ha : gridWindowSum κ (p + 1) r j ≤ K :=
        gridWindowSum_shift_le hκ p r j 1 0 le_rfl (Nat.zero_le _)
      have hb : gridWindowSum κ p (r + 1) j ≤ K :=
        gridWindowSum_shift_le hκ p r j 0 1 (Nat.zero_le _) le_rfl
      have h4 : 0 ≤ (4 : ℝ) ^ j := by positivity
      have h₁ := hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h4) hS)
      have h₂ := hB.trans ((mul_le_mul_of_nonneg_left hshift
        (mul_nonneg h4 (gridWindowSum_nonneg hκ _ _ _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb h4) hS))
      rw [← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs, hgrad, iteratedCovGrad_add]
      refine (riemannianFiberNormSq_add_le g c _ x _ _).trans ?_
      rw [riemannianFiberNormSq_iteratedCovGrad_castCcTensorRank]
      refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
      change 2 * (4 ^ j * K * S) + 2 * (4 ^ j * K * S) ≤ 4 ^ (j + 1) * K * S
      exact le_of_eq (by ring)

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_grid (Φ : DiffBilinOp g c) (j : ℕ) :
    ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g c ((r + p) + j) x
          ((iteratedCovGrad g c (r + p) j (Φ.op p r W)).toSection x) ≤
        (4 : ℝ) ^ j * gridWindowSum Φ.kappa p r j *
          ∑ q ∈ Finset.range (p + j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  intro p r W x
  exact riemannianFiberNormSq_iteratedCovGrad_grid_at (g := g) (c := c)
    (fun r => r) (fun r => r) (fun _ => rfl) (fun _ => rfl) Φ.op Φ.covGrad_op Φ.kappa Φ.kappa_nonneg x
    (fun p r W => Φ.riemannianFiberNormSq_op_le p r W x) j p r W

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem exists_riemannianFiberNormSq_iteratedCovGrad_singleSum_le (Φ : DiffBilinOp g c) :
    ∃ C : ℕ → ℕ → ℝ, (∀ r j, 0 ≤ C r j) ∧
      ∀ (r : ℕ) (W : SmoothCcTensor g c r) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g c (r + j) x
            ((iteratedCovGrad g c r j (Φ.op 0 r W)).toSection x) ≤
          C r j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  refine ⟨fun r j => (4 : ℝ) ^ j * gridWindowSum Φ.kappa 0 r j,
    fun r j => mul_nonneg (by positivity) (gridWindowSum_nonneg Φ.kappa_nonneg 0 r j),
    fun r W j x => ?_⟩
  have hgrid := Φ.riemannianFiberNormSq_iteratedCovGrad_grid j 0 r W x
  simpa only [Nat.add_zero, Nat.zero_add] using hgrid

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_singleSum_le_at
    (op : ∀ (p r : ℕ), SmoothCcTensor g c r → SmoothCcTensor g c (r + p))
    (hcovGrad_op : ∀ (p r : ℕ) (W : SmoothCcTensor g c r),
      covGrad g c (r + p) (op p r W) =
        op (p + 1) r W +
          castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1))
            (op p (r + 1) (covGrad g c r W)))
    (kappa : ℕ → ℕ → ℝ) (kappa_nonneg : ∀ p r, 0 ≤ kappa p r) (x₀ : M)
    (hriemannianFiberNormSq_at : ∀ (p r : ℕ) (W : SmoothCcTensor g c r),
      riemannianFiberNormSq (I := I) (M := M) g c (r + p) x₀ ((op p r W).toSection x₀) ≤
        kappa p r * ∑ q ∈ Finset.range (p + 1),
          riemannianFiberNormSq (I := I) (M := M) g c (r + q) x₀
            ((iteratedCovGrad g c r q W).toSection x₀)) :
    ∀ (r : ℕ) (W : SmoothCcTensor g c r) (j : ℕ),
      riemannianFiberNormSq (I := I) (M := M) g c (r + j) x₀
          ((iteratedCovGrad g c r j (op 0 r W)).toSection x₀) ≤
        ((4 : ℝ) ^ j * gridWindowSum kappa 0 r j) *
          ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x₀
              ((iteratedCovGrad g c r q W).toSection x₀) := by
  intro r W j
  have hgrid := riemannianFiberNormSq_iteratedCovGrad_grid_at (g := g) (c := c)
    (fun r => r) (fun r => r) (fun _ => rfl) (fun _ => rfl) op hcovGrad_op kappa kappa_nonneg x₀ hriemannianFiberNormSq_at j 0 r W
  simpa only [Nat.add_zero, Nat.zero_add] using hgrid

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem exists_continuous_proportional (Φ : DiffBilinOp g c) (p : ℕ) :
    ∃ C : ℕ → M → ℝ, (∀ r, Continuous (C r)) ∧ (∀ r x, 0 ≤ C r x) ∧
      ∀ r (W : SmoothCcTensor g c r) (x : M),
        riemannianFiberNormSq g c (r + p) x ((Φ.op p r W).toSection x) ≤
          C r x * ∑ q ∈ Finset.range (p + 1),
            riemannianFiberNormSq g c (r + q) x ((iteratedCovGrad g c r q W).toSection x) :=
  ⟨fun r _ => Φ.kappa p r, fun _ => continuous_const,
    fun r _ => Φ.kappa_nonneg p r, Φ.riemannianFiberNormSq_op_le p⟩

end DiffBilinOp

end Spectral
end Analysis
end DifferentialGeometry

end
