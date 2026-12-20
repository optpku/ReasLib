/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.LocalizedBall
import ReasLib.Analysis.Normed.ClosedBall

/-!
# Euclidean Covering Number Reduction

This file establishes the equivalence between covering numbers in empirical norm
and Euclidean norm. For a design matrix of positive rank, orthonormal coordinates
reduce the covering bound to a ball in the rank dimension. For an injective
design matrix with positive column dimension, this is the column dimension.

## Main Definitions

* `empiricalToEuclidean`: The identity map from EmpiricalSpace to EuclideanSpace
* `euclideanToEmpirical`: The inverse map
* `euclideanBallOrigin`: The Euclidean ball of radius r centered at origin
* `euclideanLocalizedBall`: The localized ball in Euclidean space

## Main Results

* `dist_euclidean_eq_sqrt_n_mul_dist_empirical`: Distance scaling relation
* `linearCoveringNumber_eq_euclidean`: Covering number equivalence
* `linearCoveringNumber_le_euclideanBall_rank`: Dimension reduction to the positive rank
* `linearCoveringNumber_le_euclideanBall_d`: Dimension reduction for an injective design matrix

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-! ## Euclidean Covering Number Equivalence

Convert covering in empirical norm ‖·‖_n to Euclidean norm ‖·‖_2:
N(s, B_n(δ), ‖·‖_n) = N(s√n, B_2^n(δ√n) ∩ range(X), ‖·‖_2)
-/

/-- The identity map from EmpiricalSpace n to EuclideanSpace ℝ (Fin n).
    The coordinates are unchanged. For positive `n`, empirical distances are Euclidean
    distances scaled by `1 / √n`. -/
def empiricalToEuclidean (n : ℕ) (v : EmpiricalSpace n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm v

/-- The inverse map from EuclideanSpace to EmpiricalSpace -/
def euclideanToEmpirical (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : EmpiricalSpace n :=
  WithLp.equiv 2 (Fin n → ℝ) v

/-- Converting an empirical vector to Euclidean coordinates and back recovers the empirical vector. -/
@[simp]
lemma euclideanToEmpirical_empiricalToEuclidean (v : EmpiricalSpace n) :
    euclideanToEmpirical n (empiricalToEuclidean n v) = v := by
  simp [euclideanToEmpirical, empiricalToEuclidean]

/-- Converting a Euclidean vector to empirical coordinates and back recovers the Euclidean vector. -/
@[simp]
lemma empiricalToEuclidean_euclideanToEmpirical (v : EuclideanSpace ℝ (Fin n)) :
    empiricalToEuclidean n (euclideanToEmpirical n v) = v := by
  simp [euclideanToEmpirical, empiricalToEuclidean]

/-- The empirical-to-Euclidean conversion preserves each sample coordinate. -/
lemma empiricalToEuclidean_apply (v : EmpiricalSpace n) (i : Fin n) :
    empiricalToEuclidean n v i = v i := rfl

/-- The Euclidean-to-empirical conversion preserves each sample coordinate. -/
lemma euclideanToEmpirical_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanToEmpirical n v i = v i := rfl

/-- Distance in EuclideanSpace equals √n times distance in EmpiricalSpace -/
theorem dist_euclidean_eq_sqrt_n_mul_dist_empirical (hn : 0 < n)
    (v₁ v₂ : EmpiricalSpace n) :
    dist (empiricalToEuclidean n v₁) (empiricalToEuclidean n v₂) =
    Real.sqrt n * dist v₁ v₂ := by
  -- Distance in EmpiricalSpace is empiricalNorm (v₁ - v₂)
  show ‖empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂‖ =
       Real.sqrt n * empiricalNorm n (v₁ - v₂)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- LHS: √(Σᵢ (v₁ i - v₂ i)²), RHS: √n * √(n⁻¹ * Σᵢ (v₁ i - v₂ i)²)
  rw [EuclideanSpace.norm_eq]
  unfold empiricalNorm
  -- The sums are the same
  have hsum_eq : ∑ i : Fin n, ‖(empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂) i‖ ^ 2 =
      ∑ i : Fin n, ((v₁ - v₂) i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂) i = v₁ i - v₂ i := rfl
    have h2 : (v₁ - v₂) i = v₁ i - v₂ i := rfl
    rw [h1, h2, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  -- √(S) = √n * √(n⁻¹ * S) when n > 0
  set S := ∑ i : Fin n, ((v₁ - v₂) i) ^ 2
  calc Real.sqrt S = Real.sqrt (n * ((n : ℝ)⁻¹ * S)) := by rw [mul_inv_cancel_left₀ hn_ne S]
    _ = Real.sqrt n * Real.sqrt ((n : ℝ)⁻¹ * S) := Real.sqrt_mul hn_nonneg _

/-- Norm in EuclideanSpace equals √n times empirical norm -/
theorem norm_euclidean_eq_sqrt_n_mul_empiricalNorm (hn : 0 < n) (v : EmpiricalSpace n) :
    ‖empiricalToEuclidean n v‖ = Real.sqrt n * empiricalNorm n v := by
  have h := dist_euclidean_eq_sqrt_n_mul_dist_empirical hn v 0
  have hzero : empiricalToEuclidean n (0 : EmpiricalSpace n) = 0 := by
    ext i
    rfl
  rw [dist_eq_norm, hzero, sub_zero] at h
  convert h using 2
  · show empiricalNorm n v = empiricalNorm n (v - (0 : EmpiricalSpace n))
    congr 1
    ext i
    exact (sub_zero (v i)).symm

/-- The Euclidean ball of radius r centered at origin -/
def euclideanBallOrigin (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBall r

/-- The localized ball in Euclidean space: B_2^n(δ√n) ∩ range(X) -/
def euclideanLocalizedBall (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBallOrigin n (δ * Real.sqrt n) ∩ designMatrixRange n d x

/-- Membership in Euclidean localized ball via parameter θ -/
theorem mem_euclideanLocalizedBall_iff (_hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ euclideanLocalizedBall n d δ x ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), v = designMatrixMul x θ ∧ ‖v‖ ≤ δ * Real.sqrt n := by
  unfold euclideanLocalizedBall euclideanBallOrigin designMatrixRange
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_range]
  constructor
  · rintro ⟨hball, θ, rfl⟩
    exact ⟨θ, rfl, hball⟩
  · rintro ⟨θ, rfl, hball⟩
    exact ⟨hball, θ, rfl⟩

/-- The empirical image maps to the Euclidean localized ball under the scaling.
    More precisely: empiricalToEuclidean '' linearLocalizedBallImage = euclideanLocalizedBall -/
theorem empiricalToEuclidean_image_eq (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    empiricalToEuclidean n '' linearLocalizedBallImage n d δ x =
    euclideanLocalizedBall n d δ x := by
  ext v
  rw [Set.mem_image, mem_euclideanLocalizedBall_iff hn x δ v]
  constructor
  · -- Forward: v ∈ image → v ∈ euclideanLocalizedBall
    rintro ⟨w, hw, rfl⟩
    rw [linearLocalizedBallImage_eq hn x δ] at hw
    obtain ⟨θ, hθ_norm, rfl⟩ := hw
    use θ
    constructor
    · -- empiricalToEuclidean (fun i => ⟨θ, x i⟩) = designMatrixMul x θ
      ext i
      simp [empiricalToEuclidean, designMatrixMul_apply]
    · -- ‖designMatrixMul x θ‖ ≤ δ * √n
      have heq : empiricalToEuclidean n (fun i => @inner ℝ _ _ θ (x i)) = designMatrixMul x θ := by
        ext i
        simp [empiricalToEuclidean, designMatrixMul_apply]
      rw [heq]
      exact hθ_norm
  · -- Backward: v ∈ euclideanLocalizedBall → v ∈ image
    rintro ⟨θ, rfl, hball⟩
    use fun i => @inner ℝ _ _ θ (x i)
    constructor
    · rw [linearLocalizedBallImage_eq hn x δ]
      exact ⟨θ, hball, rfl⟩
    · ext i
      simp [empiricalToEuclidean, designMatrixMul_apply]

/-- For a positive sample size, the empirical image of the linear localized ball is totally
bounded at every real radius, by comparison with a compact Euclidean closed ball. -/
lemma linearLocalizedBallImage_totallyBounded (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    TotallyBounded (linearLocalizedBallImage n d δ x) := by
  -- The image under empiricalToEuclidean is the euclideanLocalizedBall, which is totally bounded
  -- (since it's a closed and bounded set in finite dimension)
  -- Then pull back via the inverse Euclidean-to-empirical map
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- Show that empiricalToEuclidean '' linearLocalizedBallImage is totally bounded
  have himage_eq := empiricalToEuclidean_image_eq hn x δ
  have htb_euc : TotallyBounded (euclideanLocalizedBall n d δ x) := by
    -- euclideanLocalizedBall is contained in a ball of radius δ√n
    apply TotallyBounded.subset (s₂ := Metric.closedBall 0 (δ * Real.sqrt n))
    · intro v hv
      unfold euclideanLocalizedBall euclideanBallOrigin at hv
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right] at hv ⊢
      exact hv.1
    · exact (ProperSpace.isCompact_closedBall 0 _).totallyBounded
  rw [← himage_eq] at htb_euc
  -- Use that the inverse map euclideanToEmpirical is Lipschitz
  -- Pull back totally bounded via the bijection
  -- The map empiricalToEuclidean scales distances by √n, so euclideanToEmpirical divides by √n
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  -- Get a finite cover for the image
  have hε_scaled : 0 < ε * Real.sqrt n := mul_pos hε hsqrt_pos
  obtain ⟨t, ht_finite, ht_cover⟩ := Metric.totallyBounded_iff.mp htb_euc (ε * Real.sqrt n) hε_scaled
  -- Map back to EmpiricalSpace
  use t.image (euclideanToEmpirical n)
  constructor
  · exact ht_finite.image _
  · intro y hy
    -- y is in linearLocalizedBallImage
    -- empiricalToEuclidean y is in the image, so covered by some ball
    have hy_euc : empiricalToEuclidean n y ∈ empiricalToEuclidean n '' linearLocalizedBallImage n d δ x :=
      Set.mem_image_of_mem _ hy
    have hy_cover := ht_cover hy_euc
    rw [Set.mem_iUnion₂] at hy_cover
    obtain ⟨z, hz_mem, hz_ball⟩ := hy_cover
    rw [Set.mem_iUnion₂]
    refine ⟨euclideanToEmpirical n z, Set.mem_image_of_mem _ hz_mem, ?_⟩
    rw [Metric.mem_ball]
    -- dist y (euclideanToEmpirical z) = dist(empiricalToEuclidean y, z) / √n
    have hdist := dist_euclidean_eq_sqrt_n_mul_dist_empirical hn y (euclideanToEmpirical n z)
    simp only [empiricalToEuclidean_euclideanToEmpirical] at hdist
    have hdist' : dist y (euclideanToEmpirical n z) = dist (empiricalToEuclidean n y) z / Real.sqrt n := by
      have hne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
      field_simp at hdist ⊢
      linarith
    rw [hdist']
    rw [Metric.mem_ball] at hz_ball
    calc dist (empiricalToEuclidean n y) z / Real.sqrt n
        < (ε * Real.sqrt n) / Real.sqrt n := by
          apply div_lt_div_of_pos_right hz_ball hsqrt_pos
      _ = ε := by field_simp

/-- empiricalToEuclidean is a bijection from EmpiricalSpace to EuclideanSpace -/
lemma empiricalToEuclidean_bijective : Function.Bijective (empiricalToEuclidean n) := by
  constructor
  · -- Injective
    intro v₁ v₂ h
    have : euclideanToEmpirical n (empiricalToEuclidean n v₁) =
           euclideanToEmpirical n (empiricalToEuclidean n v₂) := by rw [h]
    simp at this
    exact this
  · -- Surjective
    intro v
    use euclideanToEmpirical n v
    simp

/-- For a positive sample size, an `s`-net in empirical distance maps to an
`s * √n`-net in Euclidean distance. The radius `s` may be any real number. -/
theorem isENet_empiricalToEuclidean_image (hn : 0 < n)
    {t : Finset (EmpiricalSpace n)} {s : ℝ} {S : Set (EmpiricalSpace n)}
    (hnet : IsENet t s S) :
    IsENet (t.image (empiricalToEuclidean n))
           (s * Real.sqrt n)
           (empiricalToEuclidean n '' S) := by
  rw [mul_comm s]
  exact IsENet.image_of_lipschitz (Real.sqrt_nonneg n)
    (fun x y => (dist_euclidean_eq_sqrt_n_mul_dist_empirical hn x y).le) hnet

/-- Covering number in empirical norm equals covering number in Euclidean norm with scaled radius -/
theorem linearCoveringNumber_eq_euclidean (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ} :
    linearCoveringNumber n d s δ x =
    coveringNumber (s * Real.sqrt n) (euclideanLocalizedBall n d δ x) := by
  unfold linearCoveringNumber
  rw [← empiricalToEuclidean_image_eq hn x δ, mul_comm s]
  let e : EmpiricalSpace n ≃ EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm
  exact (coveringNumber_image_eq_of_dist_mul e (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (dist_euclidean_eq_sqrt_n_mul_dist_empirical hn) s (linearLocalizedBallImage n d δ x)).symm

/-! ## Dimension Reduction

The localized set in Euclidean coordinates is a closed ball in the range of the design map.
Orthonormal coordinates on that range give a covering bound in its rank dimension, which is
the column dimension when the design map is injective.
-/

/-- The euclidean localized ball is contained in a ball in ℝ^n -/
lemma euclideanLocalizedBall_subset_ball (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) := by
  intro v hv
  unfold euclideanLocalizedBall euclideanBallOrigin at hv
  exact hv.1

/-- The euclidean localized ball is contained in the range of X -/
lemma euclideanLocalizedBall_subset_range (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆ designMatrixRange n d x := by
  intro v hv
  unfold euclideanLocalizedBall at hv
  exact hv.2

/-- Any d-dimensional subspace of a Euclidean space admits an isometric linear equivalence to ℝ^d.
    This is a fundamental result: all finite-dimensional inner product spaces of the same dimension
    are isometrically isomorphic. -/
lemma exists_linearIsometryEquiv_of_finrank_eq (hd : 0 < d) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : Module.finrank ℝ V = d) :
    Nonempty (V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  exact ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr⟩

/-- For a positive sample size and positive design rank `r`, the empirical covering number
at radius `s` is bounded by the Euclidean covering number at radius `s * √n` of the
`r`-dimensional closed ball of radius `δ * √n`. Orthonormal coordinates identify that ball
with the closed ball in the range of the design map. -/
theorem linearCoveringNumber_le_euclideanBall_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ}
    (hr : 0 < designMatrixRank x) :
    linearCoveringNumber n d s δ x ≤
    coveringNumber (s * Real.sqrt n)
      (Metric.closedBall 0 (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) := by
  classical
  rw [linearCoveringNumber_eq_euclidean hn x]
  let V := designMatrixRangeSubmodule x
  obtain ⟨e⟩ := exists_linearIsometryEquiv_of_finrank_eq hr V rfl
  have hlocalized : euclideanLocalizedBall n d δ x =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) ∩ (V : Set _) := rfl
  have hball :
      e.symm '' Metric.closedBall 0 (δ * Real.sqrt n) = Metric.closedBall (0 : V) (δ * Real.sqrt n) := by
    rw [_root_.LinearIsometryEquiv.image_closedBall, map_zero]
  rw [hlocalized, ← V.image_subtypeL_closedBall_zero, ← hball, ← Set.image_comp]
  have hisometry : Isometry (V.subtypeL ∘ e.symm) :=
    V.subtypeₗᵢ.isometry.comp e.symm.isometry
  exact coveringNumber_image_le_of_nonexpansive (fun u v => (hisometry.dist_eq u v).le)

/-- For an injective design map with positive sample size and positive column dimension `d`,
the empirical covering number at radius `s` is bounded by the Euclidean covering number
at radius `s * √n` of the `d`-dimensional closed ball of radius `δ * √n`. -/
theorem linearCoveringNumber_le_euclideanBall_d (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ}
    (hinj : Function.Injective (designMatrixMul x)) :
    linearCoveringNumber n d s δ x ≤
    coveringNumber (s * Real.sqrt n) (Metric.closedBall 0 (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) := by
  have hrank := designMatrixRank_eq_d_of_injective x hinj
  have hr : 0 < designMatrixRank x := hrank.symm ▸ hd
  have hcover := congrArg (fun k : ℕ =>
    coveringNumber (s * Real.sqrt n)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * Real.sqrt n))) hrank
  rw [← hcover]
  exact linearCoveringNumber_le_euclideanBall_rank hn x hr

end LeastSquares
