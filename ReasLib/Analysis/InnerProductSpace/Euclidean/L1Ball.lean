/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coordinate ℓ₁ balls in Euclidean space

The ℓ₁ coordinate sum defines a convex ball in Euclidean space. Thresholding the coordinates
gives deterministic estimates in terms of the Euclidean norm.
-/

@[expose] public section

open Finset Classical
open scoped BigOperators

section L1Ball

variable {d : ℕ}

/-- The sum of the absolute values of the coordinates of a Euclidean vector. -/
def l1norm (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, ‖x i‖

/-- The sublevel set of the coordinate ℓ₁ norm at radius `R`, in Euclidean space. -/
def l1Ball (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | l1norm x ≤ R}

/-- Membership in the coordinate ℓ₁-ball is the bound on the sum of coordinate norms. -/
@[simp] theorem mem_l1Ball {x : EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    x ∈ l1Ball R ↔ l1norm x ≤ R :=
  Iff.rfl

/-- The coordinate ℓ₁ sum is the norm of the same coordinates in `PiLp 1`. -/
theorem l1norm_eq_norm_toLp (x : EuclideanSpace ℝ (Fin d)) :
    l1norm x = ‖WithLp.toLp 1 x.ofLp‖ :=
  (PiLp.norm_eq_of_L1 (WithLp.toLp 1 x.ofLp)).symm

/-- The coordinate ℓ₁ norm is nonnegative. -/
lemma l1norm_nonneg (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1norm θ :=
  Finset.sum_nonneg fun i _ => norm_nonneg (θ i)

/-- The coordinate ℓ₁ norm of the zero vector is zero. -/
lemma l1norm_zero : l1norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1norm]

/-- Scaling a vector by `c` scales its coordinate ℓ₁ norm by `|c|`. -/
lemma l1norm_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    l1norm (c • θ) = |c| * l1norm θ := by
  unfold l1norm
  simp only [PiLp.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [Finset.mul_sum]

/-- The coordinate ℓ₁ norm satisfies the triangle inequality. -/
lemma l1norm_add_le (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    l1norm (θ₁ + θ₂) ≤ l1norm θ₁ + l1norm θ₂ := by
  unfold l1norm
  calc ∑ i : Fin d, ‖(θ₁ + θ₂) i‖
      ≤ ∑ i : Fin d, (‖θ₁ i‖ + ‖θ₂ i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [PiLp.add_apply]
        exact norm_add_le (θ₁ i) (θ₂ i)
    _ = (∑ i, ‖θ₁ i‖) + (∑ i, ‖θ₂ i‖) := Finset.sum_add_distrib

/-- Negation preserves the coordinate ℓ₁ norm. -/
lemma l1norm_neg (θ : EuclideanSpace ℝ (Fin d)) : l1norm (-θ) = l1norm θ := by
  unfold l1norm
  congr 1
  ext i
  simp only [PiLp.neg_apply, norm_neg]

/-- The coordinate ℓ₁ ball is convex for every real radius. -/
theorem convex_l1Ball (R : ℝ) : Convex ℝ (l1Ball (d := d) R) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_l1Ball] at hx hy ⊢
  calc
    l1norm (a • x + b • y) ≤ l1norm (a • x) + l1norm (b • y) := l1norm_add_le _ _
    _ = a * l1norm x + b * l1norm y := by
      rw [l1norm_smul, l1norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

/-!
## Peeling Inequality for ℓ₁-Balls

For θ in the ℓ₁-ball of radius 2R and τ > 0, we have:
  ‖θ‖₁ ≤ √(2R/τ + 1) · ‖θ‖₂ + 2R

This bounds the ℓ₁ norm in terms of the ℓ₂ norm via a "peeling" argument that
separates coordinates into those with large magnitude (> τ) and small magnitude (≤ τ).
-/

/-- The set of coordinates j where |θ j| > τ -/
noncomputable def largeCoords (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : Finset (Fin d) :=
  Finset.filter (fun j => τ < ‖θ j‖) Finset.univ

/-- The ℓ₁ norm decomposes as sum over large coordinates plus sum over small coordinates -/
lemma l1norm_eq_sum_large_add_small (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    l1norm θ = ∑ j ∈ largeCoords θ τ, ‖θ j‖ + ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ := by
  unfold l1norm largeCoords
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => τ < ‖θ j‖) (fun j => ‖θ j‖)]
  simp only [Finset.compl_filter]

/-- Sum over small coordinates is at most the full ℓ₁ norm -/
lemma sum_small_coords_le_l1norm (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ ≤ l1norm θ := by
  unfold l1norm
  apply Finset.sum_le_univ_sum_of_nonneg
  intro x
  exact norm_nonneg _

/-- Sum over small coordinates is bounded by 2R when θ is in the ℓ₁-ball of radius 2R -/
private lemma sum_small_coords_le (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (R : ℝ)
    (hθ : l1norm θ ≤ 2 * R) :
    ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ ≤ 2 * R :=
  le_trans (sum_small_coords_le_l1norm θ τ) hθ

/-- Cauchy-Schwarz: sum of |θ j| over large coordinates is at most √|S| · ‖θ‖₂ -/
lemma sum_large_coords_le_sqrt_card_mul_norm (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ Real.sqrt (largeCoords θ τ).card * ‖θ‖ := by
  -- Apply Cauchy-Schwarz: ∑ 1·|θⱼ| ≤ √(∑ 1²) · √(∑ |θⱼ|²)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (largeCoords θ τ) (fun _ => (1 : ℝ)) (fun j => ‖θ j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  -- Now we need √(∑_{j∈S} ‖θ j‖²) ≤ ‖θ‖
  have hsub : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2 ≤ ∑ j : Fin d, ‖θ j‖ ^ 2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro x
    exact sq_nonneg _
  have hnorm_sq : ‖θ‖ ^ 2 = ∑ j : Fin d, ‖θ j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq θ]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  have hpart_le_whole : Real.sqrt (∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2) ≤ ‖θ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg θ), hnorm_sq]
    apply Real.sqrt_le_sqrt
    exact hsub
  calc ∑ j ∈ largeCoords θ τ, ‖θ j‖
      ≤ Real.sqrt ↑(largeCoords θ τ).card * Real.sqrt (∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2) := hCS
    _ ≤ Real.sqrt ↑(largeCoords θ τ).card * ‖θ‖ := by
        apply mul_le_mul_of_nonneg_left hpart_le_whole
        exact Real.sqrt_nonneg _

/-- Cardinality of large coordinates satisfies |S| · τ < 2R + τ -/
lemma largeCoords_card_mul_lt (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    (largeCoords θ τ).card * τ < 2 * R + τ := by
  have hsum_large : ∑ j ∈ largeCoords θ τ, τ ≤ ∑ j ∈ largeCoords θ τ, ‖θ j‖ := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [largeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact le_of_lt hj
  have hsum_large' : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ l1norm θ := by
    unfold l1norm
    apply Finset.sum_le_univ_sum_of_nonneg
    intro x
    exact norm_nonneg _
  have hcard_τ : (largeCoords θ τ).card * τ = ∑ j ∈ largeCoords θ τ, τ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard_τ]
  calc ∑ j ∈ largeCoords θ τ, τ
      ≤ ∑ j ∈ largeCoords θ τ, ‖θ j‖ := hsum_large
    _ ≤ l1norm θ := hsum_large'
    _ ≤ 2 * R := hθ
    _ < 2 * R + τ := by linarith

/-- If |S| · τ < 2R + τ and τ > 0, then |S| < 2R/τ + 1 -/
private lemma largeCoords_card_lt_div_add_one (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    ((largeCoords θ τ).card : ℝ) < 2 * R / τ + 1 := by
  have h := largeCoords_card_mul_lt θ τ R hτ hθ
  have hτpos : (0 : ℝ) < τ := hτ
  have h2 : (largeCoords θ τ).card * τ / τ < (2 * R + τ) / τ := by
    exact div_lt_div_of_pos_right h hτpos
  simp only [mul_div_assoc, div_self (ne_of_gt hτpos), mul_one] at h2
  have heq : (2 * R + τ) / τ = 2 * R / τ + 1 := by field_simp
  linarith

/-- Square root of cardinality bound: √|S| ≤ √(2R/τ + 1) -/
private lemma sqrt_largeCoords_card_le (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    Real.sqrt (largeCoords θ τ).card ≤ Real.sqrt (2 * R / τ + 1) := by
  apply Real.sqrt_le_sqrt
  have h := largeCoords_card_lt_div_add_one θ τ R hτ hθ
  linarith

/-- Peeling inequality: for θ in B₁(2R) and τ > 0,
    ‖θ‖₁ ≤ √(2R/τ + 1) · ‖θ‖₂ + 2R -/
theorem l1_peeling_inequality (θ : EuclideanSpace ℝ (Fin d)) (τ R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    l1norm θ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ + 2 * R := by
  rw [l1norm_eq_sum_large_add_small θ τ]
  have h1 : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ := by
    calc ∑ j ∈ largeCoords θ τ, ‖θ j‖
        ≤ Real.sqrt (largeCoords θ τ).card * ‖θ‖ := sum_large_coords_le_sqrt_card_mul_norm θ τ
      _ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ := by
          apply mul_le_mul_of_nonneg_right
          · exact sqrt_largeCoords_card_le θ τ R hτ hθ
          · exact norm_nonneg θ
  have h2 : ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ ≤ 2 * R := sum_small_coords_le θ τ R hθ
  linarith

/-- √(a + b) ≤ √a + √b for non-negative a, b -/
private lemma sqrt_add_le_peeling {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsum_nonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by
    apply add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_sq hsum_nonneg]
  apply Real.sqrt_le_sqrt
  ring_nf
  have h1 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have h2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  have h3 : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by
    apply mul_nonneg
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg a)
    exact Real.sqrt_nonneg b
  linarith

/-- For a vector in the ℓ₁-ball of radius `2 * R`, with `R ≥ 0` and `τ > 0`, the
coordinate sum is bounded by `(√(2R) · τ^(-1/2) + 1) · ‖θ‖₂ + 2R`. -/
theorem l1_peeling_inequality' (θ : EuclideanSpace ℝ (Fin d)) (τ R : ℝ)
    (hτ : 0 < τ) (hR : 0 ≤ R) (hθ : l1norm θ ≤ 2 * R) :
    l1norm θ ≤ Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) * ‖θ‖ + ‖θ‖ + 2 * R := by
  have h := l1_peeling_inequality θ τ R hτ hθ
  -- We have √(2R/τ + 1) ≤ √(2R/τ) + 1 = √(2R) · τ^(-1/2) + 1
  have hsplit : Real.sqrt (2 * R / τ + 1) ≤ Real.sqrt (2 * R / τ) + 1 := by
    have h1 : 0 ≤ 2 * R / τ := by positivity
    have h2 : Real.sqrt (2 * R / τ + 1) ≤ Real.sqrt (2 * R / τ) + Real.sqrt 1 := by
      exact sqrt_add_le_peeling h1 (by norm_num : (0:ℝ) ≤ 1)
    simp at h2
    exact h2
  have hrewrite : Real.sqrt (2 * R / τ) = Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) := by
    rw [Real.sqrt_div' (2 * R) (le_of_lt hτ)]
    rw [div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg (le_of_lt hτ)]
    norm_num
  calc l1norm θ
      ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ + 2 * R := h
    _ ≤ (Real.sqrt (2 * R / τ) + 1) * ‖θ‖ + 2 * R := by gcongr
    _ = Real.sqrt (2 * R / τ) * ‖θ‖ + ‖θ‖ + 2 * R := by ring
    _ = Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) * ‖θ‖ + ‖θ‖ + 2 * R := by rw [hrewrite]

end L1Ball
