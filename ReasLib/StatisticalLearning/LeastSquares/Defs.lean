/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib
import ReasLib.StatisticalLearning.GaussianMeasure

/-!
# Least Squares Regression: Core Definitions

This file contains the fundamental definitions for analyzing least squares regression,
along with scaling laws for star-shaped classes and empirical norms, including the
empirical norm of the empty sample.

## Main Definitions

* `IsStarShaped` - A function class is star-shaped around 0
* `empiricalNorm` - The empirical L² norm over a sample
* `localizedBall` - Ball in a function class w.r.t. empirical norm
* `GaussianMeasure.stdGaussianPi` - Product measure of n i.i.d. standard Gaussians,
  used in the complexity integral and as the default regression noise measure
* `LocalGaussianComplexity` - Local Gaussian complexity at radius δ
* `satisfiesCriticalInequality` - The critical inequality G_n(δ)/δ ≤ δ/(2σ)
* `shiftedClass` - The shifted function class F - {f*}
* `isLeastSquaresEstimator` - Definition of least squares estimator
* `RegressionModel` - The regression model y_i = f*(x_i) + σw_i

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure

namespace LeastSquares

variable {X : Type*}

/-- Star-shaped set: A set H of functions is star-shaped around 0 if:
1. The zero function is in H
2. For any h ∈ H and α ∈ [0,1], we have α • h ∈ H -/
def IsStarShaped (H : Set (X → ℝ)) : Prop :=
  (0 : X → ℝ) ∈ H ∧ ∀ h ∈ H, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (α • h) ∈ H

/-- A star-shaped function class is closed under scaling by any scalar in `[0, 1]`. -/
lemma IsStarShaped.smul_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α • h ∈ H :=
  hH.2 h hh α hα0 hα1

/-- The zero function belongs to every star-shaped function class. -/
lemma IsStarShaped.zero_mem {H : Set (X → ℝ)} (hH : IsStarShaped H) :
    (0 : X → ℝ) ∈ H :=
  hH.1

/-- A function class is star-shaped exactly when it contains zero and is star-convex
with center zero. -/
lemma isStarShaped_iff (H : Set (X → ℝ)) :
    IsStarShaped H ↔ (0 : X → ℝ) ∈ H ∧ StarConvex ℝ (0 : X → ℝ) H := by
  constructor
  · rintro ⟨hzero, hscale⟩
    refine ⟨hzero, ?_⟩
    intro h hh a b ha hb hab
    simpa only [smul_zero, zero_add] using hscale h hh b hb (by linarith)
  · rintro ⟨hzero, hstar⟩
    refine ⟨hzero, ?_⟩
    intro h hh t ht ht'
    simpa only [smul_zero, zero_add] using
      hstar hh (a := 1 - t) (b := t) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)

/-- The empirical L² norm: ‖f‖_n = √(n⁻¹ Σᵢ fᵢ²) -/
noncomputable def empiricalNorm (n : ℕ) (f : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ k : Fin n, f k ^ 2)

/-- Scaling a sample vector by a real scalar multiplies its empirical norm by the absolute
value of that scalar, including for the empty sample. -/
lemma empiricalNorm_smul (n : ℕ) (α : ℝ) (f : Fin n → ℝ) :
    empiricalNorm n (α • f) = |α| * empiricalNorm n f := by
  unfold empiricalNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  have h_rearrange : (n : ℝ)⁻¹ * (α ^ 2 * ∑ i, f i ^ 2) = α ^ 2 * ((n : ℝ)⁻¹ * ∑ i, f i ^ 2) := by
    ring
  rw [h_rearrange, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]

/-- For a nonnegative scalar `α`, the empirical norm of `α • f` is `α` times that of `f`. -/
lemma empiricalNorm_smul_of_nonneg {n : ℕ} {f : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    empiricalNorm n (α • f) = α * empiricalNorm n f := by
  rw [empiricalNorm_smul, abs_of_nonneg hα]

/-- The empirical norm equals the Euclidean norm of the sample vector scaled by the square
root of the inverse sample size, including for the empty sample. -/
lemma empiricalNorm_eq_scaled_euclideanNorm (n : ℕ) (f : Fin n → ℝ) :
    empiricalNorm n f =
      Real.sqrt ((n : ℝ)⁻¹) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm f‖ := by
  have coord (i : Fin n) : (EuclideanSpace.equiv (Fin n) ℝ).symm f i = f i := rfl
  rw [empiricalNorm, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
    EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, coord]

/-- The squared empirical norm equals n⁻¹ Σᵢ fᵢ² -/
lemma empiricalNorm_sq (n : ℕ) (f : Fin n → ℝ) :
    (empiricalNorm n f) ^ 2 = (n : ℝ)⁻¹ * ∑ k : Fin n, f k ^ 2 := by
  unfold empiricalNorm
  rw [sq_sqrt]
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · exact sum_nonneg fun i _ => sq_nonneg _

/-- Empirical norm is non-negative -/
lemma empiricalNorm_nonneg (n : ℕ) (f : Fin n → ℝ) : 0 ≤ empiricalNorm n f :=
  Real.sqrt_nonneg _

/-- Empirical norm of zero is zero -/
lemma empiricalNorm_zero (n : ℕ) : empiricalNorm n (0 : Fin n → ℝ) = 0 := by
  unfold empiricalNorm
  simp

/-- The empirical norm is zero when n = 0 -/
lemma empiricalNorm_eq_zero_of_n_eq_zero (f : Fin 0 → ℝ) :
    empiricalNorm 0 f = 0 := by
  unfold empiricalNorm
  simp

/-- Empirical norm is symmetric under negation: ‖-f‖_n = ‖f‖_n -/
lemma empiricalNorm_neg (n : ℕ) (f : Fin n → ℝ) : empiricalNorm n (-f) = empiricalNorm n f := by
  unfold empiricalNorm
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply, neg_sq]

/-- The unscaled Euclidean length of a coordinate vector is the square root of the sum of its squared coordinates. -/
noncomputable def euclideanNorm (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)

/-- Euclidean length is nonnegative for every coordinate vector. -/
lemma euclideanNorm_nonneg (n : ℕ) (v : Fin n → ℝ) : 0 ≤ euclideanNorm n v :=
  Real.sqrt_nonneg _

/-- The Euclidean length of a coordinate vector is its norm after transport to
`EuclideanSpace` by the inverse coordinate equivalence. -/
lemma euclideanNorm_eq_norm (n : ℕ) (v : Fin n → ℝ) :
    euclideanNorm n v = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
  have coord (i : Fin n) : (EuclideanSpace.equiv (Fin n) ℝ).symm v i = v i := rfl
  rw [euclideanNorm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, coord]

/-- The empirical norm satisfies Minkowski's inequality for coordinatewise addition. -/
lemma empiricalNorm_add_le (n : ℕ) (a b : Fin n → ℝ) :
    empiricalNorm n (fun i => a i + b i) ≤ empiricalNorm n a + empiricalNorm n b := by
  simp only [empiricalNorm_eq_scaled_euclideanNorm, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (norm_add_le ((EuclideanSpace.equiv (Fin n) ℝ).symm a)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm b)) (Real.sqrt_nonneg _)

/-- The empirical norm of the coordinatewise difference is at most the sum of the two norms. -/
lemma empiricalNorm_sub_le (n : ℕ) (a b : Fin n → ℝ) :
    empiricalNorm n (fun i => a i - b i) ≤ empiricalNorm n a + empiricalNorm n b := by
  simpa only [Pi.neg_apply, ← sub_eq_add_neg, empiricalNorm_neg] using
    empiricalNorm_add_le n a (-b)

/-- The type of sample vectors with empirical distance
`dist a b = √(n⁻¹ Σᵢ (aᵢ - bᵢ)²)`. -/
def EmpiricalSpace (n : ℕ) := Fin n → ℝ

namespace EmpiricalSpace

/-- The default sample vector has every coordinate equal to zero. -/
instance (n : ℕ) : Inhabited (EmpiricalSpace n) := ⟨fun _ => 0⟩

/-- The zero sample vector has every coordinate equal to zero. -/
instance (n : ℕ) : Zero (EmpiricalSpace n) := ⟨fun _ => 0⟩

/-- Addition of sample vectors is coordinatewise. -/
instance (n : ℕ) : Add (EmpiricalSpace n) := ⟨fun a b i => a i + b i⟩

/-- Subtraction of sample vectors is coordinatewise. -/
instance (n : ℕ) : Sub (EmpiricalSpace n) := ⟨fun a b i => a i - b i⟩

/-- Negation of a sample vector is coordinatewise. -/
instance (n : ℕ) : Neg (EmpiricalSpace n) := ⟨fun a i => -a i⟩

/-- Distance in EmpiricalSpace is the empirical norm of the difference -/
noncomputable instance instDist (n : ℕ) : Dist (EmpiricalSpace n) where
  dist a b := empiricalNorm n (a - b)

/-- The extended empirical distance is the image of the real distance in `ℝ≥0∞`. -/
noncomputable instance instEDist (n : ℕ) : EDist (EmpiricalSpace n) where
  edist a b := ENNReal.ofReal (dist a b)

/-- dist(a, a) = 0 -/
lemma dist_self (n : ℕ) (a : EmpiricalSpace n) : dist a a = 0 := by
  show empiricalNorm n (a - a) = 0
  have h : (a - a : EmpiricalSpace n) = 0 := by
    funext i
    show a i - a i = (0 : Fin n → ℝ) i
    simp
  rw [h]
  exact empiricalNorm_zero n

/-- dist(a, b) = dist(b, a) -/
lemma dist_comm (n : ℕ) (a b : EmpiricalSpace n) : dist a b = dist b a := by
  show empiricalNorm n (a - b) = empiricalNorm n (b - a)
  have h : (a - b : EmpiricalSpace n) = -(b - a) := by
    funext i
    show a i - b i = -(b i - a i)
    ring
  rw [h]
  exact empiricalNorm_neg n _

/-- dist(a, b) ≥ 0 -/
lemma dist_nonneg (n : ℕ) (a b : EmpiricalSpace n) : 0 ≤ dist a b :=
  empiricalNorm_nonneg n (a - b)

/-- Triangle inequality: dist(a, c) ≤ dist(a, b) + dist(b, c) -/
lemma dist_triangle (n : ℕ) (a b c : EmpiricalSpace n) :
    dist a c ≤ dist a b + dist b c := by
  show empiricalNorm n (a - c) ≤ empiricalNorm n (a - b) + empiricalNorm n (b - c)
  unfold empiricalNorm
  -- Expand subtraction in EmpiricalSpace
  have eq_ac : ∀ k, (a - c : EmpiricalSpace n) k = a k - c k := fun k => rfl
  have eq_ab : ∀ k, (a - b : EmpiricalSpace n) k = a k - b k := fun k => rfl
  have eq_bc : ∀ k, (b - c : EmpiricalSpace n) k = b k - c k := fun k => rfl
  simp_rw [eq_ac, eq_ab, eq_bc]
  by_cases hn : n = 0
  · simp [hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hn_pos)
  -- Factor out √(n⁻¹) and use EuclideanSpace norm
  have h_factor : ∀ f : Fin n → ℝ, Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (f i)^2) =
      Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (∑ i, (f i)^2) := fun f => by
    rw [Real.sqrt_mul hn_inv_nonneg]
  rw [h_factor (fun i => a i - c i), h_factor (fun i => a i - b i),
      h_factor (fun i => b i - c i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  -- Convert to EuclideanSpace norms using the equivalence
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let a' : EuclideanSpace ℝ (Fin n) := e.symm a
  let b' : EuclideanSpace ℝ (Fin n) := e.symm b
  let c' : EuclideanSpace ℝ (Fin n) := e.symm c
  -- The equivalence preserves function values
  have h_a' : ∀ i, a' i = a i := fun i => rfl
  have h_b' : ∀ i, b' i = b i := fun i => rfl
  have h_c' : ∀ i, c' i = c i := fun i => rfl
  have h_norm : ∀ (x y : EuclideanSpace ℝ (Fin n)),
      Real.sqrt (∑ i, (x i - y i)^2) = ‖x - y‖ := fun x y => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  -- Rewrite using the equalities
  simp only [← h_a', ← h_b', ← h_c']
  rw [h_norm a' c', h_norm a' b', h_norm b' c']
  -- a - c = (a - b) + (b - c), then use norm_add_le
  have h_eq : a' - c' = (a' - b') + (b' - c') := (sub_add_sub_cancel a' b' c').symm
  rw [h_eq]
  exact norm_add_le (a' - b') (b' - c')

/-- The extended empirical distance equals `ENNReal.ofReal` of the real distance. -/
lemma edist_dist (n : ℕ) (a b : EmpiricalSpace n) :
    edist a b = ENNReal.ofReal (dist a b) := rfl

/-- EmpiricalSpace is a PseudoMetricSpace with empirical norm distance -/
noncomputable instance instPseudoMetricSpace (n : ℕ) : PseudoMetricSpace (EmpiricalSpace n) where
  toDist := instDist n
  edist := (instEDist n).edist
  dist_self := dist_self n
  dist_comm := dist_comm n
  dist_triangle := dist_triangle n
  edist_dist := edist_dist n

/-- The coordinate function of an empirical sample vector. -/
def toFun (n : ℕ) (v : EmpiricalSpace n) : Fin n → ℝ := v

/-- The empirical sample vector with the given coordinate function. -/
def ofFun (n : ℕ) (v : Fin n → ℝ) : EmpiricalSpace n := v

/-- Reading the coordinates of a sample vector constructed from a function recovers that
function. -/
@[simp]
lemma toFun_ofFun (n : ℕ) (v : Fin n → ℝ) : toFun n (ofFun n v) = v := rfl

/-- Reconstructing a sample vector from its coordinate function recovers the vector. -/
@[simp]
lemma ofFun_toFun (n : ℕ) (v : EmpiricalSpace n) : ofFun n (toFun n v) = v := rfl

end EmpiricalSpace

/-- Each squared coordinate is at most the sample size times the squared empirical norm. -/
lemma EmpiricalSpace.coord_sq_le (n : ℕ) (i : Fin n) (v : EmpiricalSpace n) :
    (v i)^2 ≤ n * (empiricalNorm n v)^2 := by
  have hn_pos : 0 < n := Fin.pos i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
  unfold empiricalNorm
  rw [sq_sqrt (by positivity : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (v j)^2)]
  have h_single : (v i : ℝ)^2 ≤ ∑ j : Fin n, (v j : ℝ)^2 := by
    exact Finset.single_le_sum (f := fun j => (v j : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc (v i)^2 ≤ ∑ j : Fin n, (v j)^2 := h_single
    _ = n * ((n : ℝ)⁻¹ * ∑ j : Fin n, (v j)^2) := by field_simp

/-- Each coordinate projection is continuous in the empirical metric. The absolute
coordinate difference is at most `√n` times the empirical distance. -/
lemma EmpiricalSpace.continuous_coord (n : ℕ) (i : Fin n) :
    Continuous (fun v : EmpiricalSpace n => v i) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  use ε / (Real.sqrt n + 1)
  refine ⟨by positivity, fun v' hdist => ?_⟩
  -- Need: |v' i - v i| < ε
  -- Key bound: |v' i - v i| ≤ √n · dist v' v
  have h_coord_bound : |v' i - v i| ≤ Real.sqrt n * dist v' v := by
    have h_sq : (v' i - v i)^2 ≤ n * (dist v' v)^2 := by
      have h := EmpiricalSpace.coord_sq_le n i (v' - v)
      change (v' i - v i)^2 ≤ n * (empiricalNorm n (v' - v))^2
      have hcoord : (v' - v : EmpiricalSpace n) i = v' i - v i := rfl
      simpa [hcoord] using h
    have h1 : Real.sqrt ((v' i - v i)^2) ≤ Real.sqrt (n * (dist v' v)^2) :=
      Real.sqrt_le_sqrt h_sq
    have h2 : Real.sqrt (n * (dist v' v)^2) = Real.sqrt n * Real.sqrt ((dist v' v)^2) :=
      Real.sqrt_mul (Nat.cast_nonneg n) _
    have h3 : Real.sqrt ((dist v' v)^2) = |dist v' v| := Real.sqrt_sq_eq_abs _
    have h4 : |dist v' v| = dist v' v := abs_of_nonneg (EmpiricalSpace.dist_nonneg n v' v)
    rw [Real.sqrt_sq_eq_abs] at h1
    rw [h2, h3, h4] at h1
    exact h1
  have h_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  calc |v' i - v i|
      ≤ Real.sqrt n * dist v' v := h_coord_bound
    _ < Real.sqrt n * (ε / (Real.sqrt n + 1)) := by
        apply mul_lt_mul_of_pos_left hdist h_sqrt_pos
    _ ≤ ε := by
        have h1 : Real.sqrt n ≤ Real.sqrt n + 1 := le_add_of_nonneg_right (by norm_num)
        have h2 : Real.sqrt n + 1 > 0 := by linarith
        calc Real.sqrt n * (ε / (Real.sqrt n + 1))
            = ε * (Real.sqrt n / (Real.sqrt n + 1)) := by ring
          _ ≤ ε * 1 := by nlinarith [div_le_one_of_le₀ h1 (le_of_lt h2)]
          _ = ε := mul_one ε

/-- Empirical metric image: Map a function g : X → ℝ to its empirical representation in EmpiricalSpace n.
This is the evaluation at sample points: g ↦ (g(x₁), ..., g(xₙ)). -/
def empiricalMetricImage {X : Type*} (n : ℕ) (x : Fin n → X) (g : X → ℝ) : EmpiricalSpace n :=
  fun i => g (x i)

/-- The distance between empiricalMetricImages equals the empirical norm of pointwise differences -/
lemma dist_empiricalMetricImage {X : Type*} (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    dist (empiricalMetricImage n x g₁) (empiricalMetricImage n x g₂) =
    empiricalNorm n (fun i => g₁ (x i) - g₂ (x i)) := by
  rfl

/-- The empirical distance between two functions is the empirical norm of their difference
evaluated on the sample. -/
noncomputable def empiricalDist (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) : ℝ :=
  empiricalNorm n (fun i => g₁ (x i) - g₂ (x i))

/-- The empirical distance is nonnegative. -/
lemma empiricalDist_nonneg (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    0 ≤ empiricalDist n x g₁ g₂ := by
  rw [empiricalDist, ← dist_empiricalMetricImage n x g₁ g₂]
  exact dist_nonneg

/-- The empirical distance is symmetric. -/
lemma empiricalDist_comm (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    empiricalDist n x g₁ g₂ = empiricalDist n x g₂ g₁ := by
  simp only [empiricalDist, ← dist_empiricalMetricImage n x g₁ g₂,
    ← dist_empiricalMetricImage n x g₂ g₁]
  exact dist_comm _ _

/-- The empirical distance from a function to itself is zero. -/
lemma empiricalDist_self (n : ℕ) (x : Fin n → X) (g : X → ℝ) :
    empiricalDist n x g g = 0 := by
  rw [empiricalDist, ← dist_empiricalMetricImage n x g g, dist_self]

/-- The empirical distance satisfies the triangle inequality. -/
lemma empiricalDist_triangle (n : ℕ) (x : Fin n → X) (g₁ g₂ g₃ : X → ℝ) :
    empiricalDist n x g₁ g₃ ≤ empiricalDist n x g₁ g₂ + empiricalDist n x g₂ g₃ := by
  simp only [empiricalDist, ← dist_empiricalMetricImage n x g₁ g₃,
    ← dist_empiricalMetricImage n x g₁ g₂, ← dist_empiricalMetricImage n x g₂ g₃]
  exact dist_triangle _ _ _

/-- The localized ball B_n(δ; H) = {h ∈ H : ‖h‖_n ≤ δ} -/
def localizedBall {n : ℕ} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {h ∈ H | empiricalNorm n (fun i => h (x i)) ≤ δ}

/-- A function belongs to the localized ball exactly when it lies in the class and its
empirical norm on the sample is at most the radius. -/
lemma mem_localizedBall {n : ℕ} {H : Set (X → ℝ)} {δ : ℝ} {x : Fin n → X}
    {h : X → ℝ} :
    h ∈ localizedBall H δ x ↔ h ∈ H ∧ empiricalNorm n (fun i => h (x i)) ≤ δ :=
  Iff.rfl

/-- The local Gaussian complexity is the Bochner integral under the standard Gaussian
product measure of the real indexed supremum of the absolute normalized correlations
`|n⁻¹ Σᵢ wᵢh(xᵢ)|` over the localized ball. The integral and supremum use Lean's
totalized conventions. -/
noncomputable def LocalGaussianComplexity (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) : ℝ :=
  ∫ w, ⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂(stdGaussianPi n)

/-- The critical inequality: G_n(δ)/δ ≤ δ/(2σ) -/
def satisfiesCriticalInequality (n : ℕ) (σ δ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Prop :=
  LocalGaussianComplexity n H δ x / δ ≤ δ / (2 * σ)

/-- The shifted class F* = F - {f*} = {f - f* : f ∈ F} -/
def shiftedClass (F : Set (X → ℝ)) (f_star : X → ℝ) : Set (X → ℝ) :=
  {h | ∃ f ∈ F, h = f - f_star}

/-- f - f* is in the shifted class when f ∈ F -/
lemma mem_shiftedClass_of_mem {F : Set (X → ℝ)} {f_star f : X → ℝ} (hf : f ∈ F) :
    f - f_star ∈ shiftedClass F f_star :=
  ⟨f, hf, rfl⟩

/-- 0 is in the shifted class when f* ∈ F -/
lemma zero_mem_shiftedClass_of_f_star_mem {F : Set (X → ℝ)} {f_star : X → ℝ} (hf : f_star ∈ F) :
    (0 : X → ℝ) ∈ shiftedClass F f_star := by
  use f_star, hf
  ext x
  simp

/-- A function f_hat is the least squares estimator if:
1. f_hat ∈ F
2. For all f ∈ F: Σᵢ(yᵢ - f_hat(xᵢ))² ≤ Σᵢ(yᵢ - f(xᵢ))² -/
def isLeastSquaresEstimator {n : ℕ} (y : Fin n → ℝ) (F : Set (X → ℝ)) (x : Fin n → X)
    (f_hat : X → ℝ) : Prop :=
  f_hat ∈ F ∧ ∀ f ∈ F, ∑ i, (y i - f_hat (x i))^2 ≤ ∑ i, (y i - f (x i))^2

/-- A least-squares estimator belongs to the function class and minimizes the sum of
squared residuals on that class. -/
lemma isLeastSquaresEstimator_iff_isMinOn {n : ℕ} (y : Fin n → ℝ) (F : Set (X → ℝ))
    (x : Fin n → X) (f_hat : X → ℝ) :
    isLeastSquaresEstimator y F x f_hat ↔
      f_hat ∈ F ∧ IsMinOn (fun f => ∑ i, (y i - f (x i)) ^ 2) F f_hat := by
  simp only [isLeastSquaresEstimator, isMinOn_iff]

/-- The optimality condition of least squares -/
lemma isLeastSquaresEstimator.le_of_mem {n : ℕ} {y : Fin n → ℝ} {F : Set (X → ℝ)} {x : Fin n → X}
    {f_hat : X → ℝ} (h : isLeastSquaresEstimator y F x f_hat) {f : X → ℝ} (hf : f ∈ F) :
    ∑ i, (y i - f_hat (x i))^2 ≤ ∑ i, (y i - f (x i))^2 :=
  h.2 f hf

/-! ### Regression Model -/

/-- A regression model specifies design points, a true regression function, a positive
noise scale, and a noise measure. The noise measure can be any measure on the sample
vectors and defaults to the product of `n` independent standard Gaussian laws.
For a noise vector `w`, the model response is `yᵢ = f*(xᵢ) + σ * wᵢ`. -/
structure RegressionModel (n : ℕ) (X : Type*) where
  /-- Design points -/
  x : Fin n → X
  /-- True regression function -/
  f_star : X → ℝ
  /-- Noise scale -/
  σ : ℝ
  /-- σ is positive -/
  hσ_pos : 0 < σ
  /-- Measure on noise vectors, with the standard Gaussian product measure as its default. -/
  noiseDistribution : Measure (Fin n → ℝ) := stdGaussianPi n

variable {n : ℕ}

/-- The response given a noise realization:
y_i = f*(x_i) + σ * w_i -/
def RegressionModel.response (M : RegressionModel n X) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => M.f_star (M.x i) + M.σ * w i

/-- Response at index i equals f*(x_i) + σ * w_i -/
@[simp]
lemma RegressionModel.response_apply (M : RegressionModel n X) (w : Fin n → ℝ) (i : Fin n) :
    M.response w i = M.f_star (M.x i) + M.σ * w i := rfl

/-- σ² is positive -/
lemma RegressionModel.sq_σ_pos (M : RegressionModel n X) : 0 < M.σ ^ 2 :=
  sq_pos_of_pos M.hσ_pos

/-- σ is non-negative -/
lemma RegressionModel.σ_nonneg (M : RegressionModel n X) : 0 ≤ M.σ :=
  le_of_lt M.hσ_pos

end LeastSquares
