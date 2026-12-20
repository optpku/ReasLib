/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib
import ReasLib.StatisticalLearning.LeastSquares.Defs
import ReasLib.StatisticalLearning.CoveringNumber

/-!
# ℓ₁-Constrained Linear Predictor Class

This file defines the ℓ₁-constrained linear predictor class F = {f_θ(·) = ⟨θ, ·⟩ : θ ∈ B₁^d(R)}
and proves convexity for every radius and star-shapedness for nonnegative radii.

## Main Definitions

* `l1PredictorClass`: The class of ℓ₁-constrained linear predictors

## Main Results

* `zero_mem_l1PredictorClass`: The zero function is in F when R ≥ 0
* `smul_mem_l1PredictorClass`: If α ∈ [0,1] and f ∈ F, then αf ∈ F
* `l1PredictorClass_isStarShaped`: F is star-shaped when R ≥ 0
* `convex_l1PredictorClass`: F is convex for every real radius
* `mem_l1PredictorClass_iff`: f ∈ F ↔ ∃ θ with ‖θ‖₁ ≤ R and f = ⟨θ, ·⟩

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal InnerProductSpace

namespace LeastSquares

variable {n d : ℕ}

/-! ## ℓ₁-Constrained Linear Predictor Class

The class of ℓ₁-constrained linear predictors F = {f_θ(·) = ⟨θ, ·⟩ : θ ∈ B₁^d(R)}
-/

/-- The class of ℓ₁-constrained linear predictors: functions of the form x ↦ ⟨θ, x⟩
for θ ∈ B₁^d(R), i.e., ‖θ‖₁ ≤ R. -/
def l1PredictorClass (d : ℕ) (R : ℝ) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ f = fun x => @inner ℝ _ _ θ x}

/-- A function belongs to the class exactly when it is the inner product with a vector whose
coordinate ℓ₁ norm is at most `R`. -/
lemma mem_l1PredictorClass_iff {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} :
    f ∈ l1PredictorClass d R ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ f = fun x => @inner ℝ _ _ θ x := by
  rfl

/-- The constrained predictor class is the image of the coordinate ℓ₁ ball under the map
sending a vector to its inner-product predictor. -/
theorem l1PredictorClass_eq_image (d : ℕ) (R : ℝ) :
    l1PredictorClass d R =
      (fun (θ : EuclideanSpace ℝ (Fin d)) x => ⟪θ, x⟫_ℝ) '' l1Ball R := by
  ext f
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, mem_l1Ball.mpr hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, mem_l1Ball.mp hθ, rfl⟩

/-- The ℓ₁-constrained predictor class is convex for every real radius. -/
theorem convex_l1PredictorClass (d : ℕ) (R : ℝ) :
    Convex ℝ (l1PredictorClass d R) := by
  rw [l1PredictorClass_eq_image]
  exact (convex_l1Ball (d := d) R).linear_image
    (LinearMap.pi fun x : EuclideanSpace ℝ (Fin d) =>
      (innerₗ (EuclideanSpace ℝ (Fin d))).flip x)

/-- Zero function is in l1PredictorClass (with θ = 0) when R ≥ 0 -/
lemma zero_mem_l1PredictorClass {R : ℝ} (hR : 0 ≤ R) :
    (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ l1PredictorClass d R := by
  use 0
  refine ⟨?_, ?_⟩
  · simpa only [l1norm_zero] using hR
  · ext x
    simp only [Pi.zero_apply, inner_zero_left]

/-- Scalar multiplication preserves membership for α ∈ [0,1] -/
lemma smul_mem_l1PredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {α : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • f ∈ l1PredictorClass d R := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  use α • θ
  constructor
  · -- ‖α • θ‖₁ ≤ R
    calc l1norm (α • θ) = |α| * l1norm θ := l1norm_smul α θ
      _ = α * l1norm θ := by rw [abs_of_nonneg hα_pos]
      _ ≤ 1 * l1norm θ := by apply mul_le_mul_of_nonneg_right hα_le (l1norm_nonneg θ)
      _ = l1norm θ := one_mul _
      _ ≤ R := hθ_norm
  · ext x
    simp only [Pi.smul_apply, smul_eq_mul, hθ_eq, inner_smul_left, RCLike.conj_to_real]

/-- The ℓ₁-constrained predictor class is star-shaped when R ≥ 0 -/
theorem l1PredictorClass_isStarShaped {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (l1PredictorClass d R) := by
  constructor
  · exact zero_mem_l1PredictorClass hR
  · intro h hh α hα_pos hα_le
    exact smul_mem_l1PredictorClass hh hα_pos hα_le

/-- The inner-product predictor represented by `θ` belongs to the class at radius `R`
when the coordinate ℓ₁ norm of `θ` is at most `R`. -/
lemma linearPredictor_mem_l1PredictorClass {θ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hθ : l1norm θ ≤ R) :
    (fun x => @inner ℝ _ _ θ x) ∈ l1PredictorClass d R :=
  ⟨θ, hθ, rfl⟩

/-- Addition in l1PredictorClass: if f, g ∈ F with radii R₁, R₂, then f + g is in F with radius R₁ + R₂ -/
lemma add_mem_l1PredictorClass_of_radii {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f + g ∈ l1PredictorClass d (R₁ + R₂) := by
  obtain ⟨θ₁, hθ₁_norm, hθ₁_eq⟩ := hf
  obtain ⟨θ₂, hθ₂_norm, hθ₂_eq⟩ := hg
  use θ₁ + θ₂
  constructor
  · -- ‖θ₁ + θ₂‖₁ ≤ R₁ + R₂
    calc l1norm (θ₁ + θ₂) ≤ l1norm θ₁ + l1norm θ₂ := l1norm_add_le θ₁ θ₂
      _ ≤ R₁ + R₂ := add_le_add hθ₁_norm hθ₂_norm
  · ext x
    simp only [Pi.add_apply, hθ₁_eq, hθ₂_eq, inner_add_left]

/-- Negation preserves l1PredictorClass membership -/
lemma neg_mem_l1PredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    (hf : f ∈ l1PredictorClass d R) :
    -f ∈ l1PredictorClass d R := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  use -θ
  constructor
  · rw [l1norm_neg]; exact hθ_norm
  · ext x
    simp only [Pi.neg_apply, hθ_eq, inner_neg_left]

/-- Subtraction: if f ∈ F(R₁) and g ∈ F(R₂), then f - g ∈ F(R₁ + R₂) -/
lemma sub_mem_l1PredictorClass_of_radii {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f - g ∈ l1PredictorClass d (R₁ + R₂) := by
  have hsub : f - g = f + (-g) := sub_eq_add_neg f g
  rw [hsub]
  exact add_mem_l1PredictorClass_of_radii hf (neg_mem_l1PredictorClass hg)

/-- A member of the predictor class has a representing vector of coordinate ℓ₁ norm at most
`R` whose inner product agrees with the function at every input. -/
lemma exists_param_of_mem_l1PredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    (hf : f ∈ l1PredictorClass d R) :
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ ∀ x, f x = @inner ℝ _ _ θ x := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  exact ⟨θ, hθ_norm, fun x => congrFun hθ_eq x⟩

/-- A convex combination of two predictors at radius `R` belongs to the same class. -/
lemma convex_comb_mem_l1PredictorClass {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {t : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hg : g ∈ l1PredictorClass d R)
    (ht_pos : 0 ≤ t) (ht_le : t ≤ 1) :
    t • f + (1 - t) • g ∈ l1PredictorClass d R := by
  have hconv := convex_l1PredictorClass d R
  rw [convex_iff_add_mem] at hconv
  have hsum : t + (1 - t) = 1 := by ring
  exact hconv hf hg ht_pos (sub_nonneg.mpr ht_le) hsum

end LeastSquares
