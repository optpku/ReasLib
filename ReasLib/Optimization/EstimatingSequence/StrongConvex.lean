/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GradientModel
public import ReasLib.Analysis.Convex.StrongConvex.FirstOrder
public import ReasLib.Optimization.EstimatingSequence

/-!
# Estimating sequences from strongly convex lower models

Each update interpolates the preceding model with a first-order Taylor
model plus a centered quadratic of curvature `μ`. Strong convexity makes
that regularized Taylor model a lower bound for the objective. With
interpolation coefficients in `[0, 1]`, the resulting model satisfies the
affine upper estimate at each stage. If the associated weights tend to
zero, the models and weights form an estimating sequence.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

open AffineMap
open ReasLib.Analysis.Convex (gradientAffineModel)
open ReasLib.Optimization (estimatingWeight)
open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section

variable (μ : ℝ) (f φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ)

/-- The sequence starting from `φ₀` and interpolating at each step with the first-order Taylor
model at `y k` regularized by the centered quadratic penalty of curvature `μ`. -/
@[expose] def strongConvexEstimatingFunction
    (μ : ℝ) (f φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ) :
    ℕ → E → ℝ
  | 0 => φ₀
  | k + 1 =>
      lineMap
        (strongConvexEstimatingFunction μ f φ₀ y α k)
        (quadraticallyRegularizedObjective (gradientAffineModel f (y k)) μ (y k))
        (α k)

/-- The estimating-sequence functions start from the initial model `φ₀`. -/
@[simp] theorem strongConvexEstimatingFunction_zero :
    strongConvexEstimatingFunction μ f φ₀ y α 0 = φ₀ := rfl

/-- The estimating-sequence functions satisfy their defining affine update with the centered
quadratic regularization of the first-order Taylor model. -/
theorem strongConvexEstimatingFunction_succ
    (k : ℕ) :
    strongConvexEstimatingFunction μ f φ₀ y α (k + 1) =
      lineMap
        (strongConvexEstimatingFunction μ f φ₀ y α k)
        (quadraticallyRegularizedObjective (gradientAffineModel f (y k)) μ (y k))
        (α k) := rfl

/-- At each point, the successor value interpolates the previous value with the affine-quadratic
model formed from the gradient and squared distance to the sample point. -/
@[simp] theorem strongConvexEstimatingFunction_succ_apply
    (k : ℕ) (x : E) :
    strongConvexEstimatingFunction μ f φ₀ y α (k + 1) x =
      (1 - α k) * strongConvexEstimatingFunction μ f φ₀ y α k x +
        α k * (f (y k) + inner ℝ (∇ f (y k)) (x - y k) +
          (μ / 2) * ‖x - y k‖ ^ (2 : ℕ)) := by
  simpa only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    quadraticallyRegularizedObjective_apply, firstOrderTaylorModelAt_apply] using
    congrFun
      (strongConvexEstimatingFunction_succ μ f φ₀ y α k)
      x

end

/-- The recursive estimating-sequence weights stay in the interval
`[0, 1]` when each coefficient `αₖ` does. -/
private theorem estimatingWeight_mem_Icc
    {α : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k, estimatingWeight α k ∈ Set.Icc (0 : ℝ) 1
  | 0 => by
      -- The initial weight is exactly `1`.
      simp [estimatingWeight]
  | k + 1 => by
      -- The successor weight is the product of two factors already known to lie in `[0, 1]`.
      rcases estimatingWeight_mem_Icc hα k with ⟨hk_nonneg, hk_le_one⟩
      rcases hα k with ⟨hα_nonneg, hα_le_one⟩
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hα_le_one) hk_nonneg
      · change (1 - α k) * estimatingWeight α k ≤ 1
        calc
          (1 - α k) * estimatingWeight α k ≤ (1 - α k) * 1 :=
            mul_le_mul_of_nonneg_left hk_le_one (sub_nonneg.mpr hα_le_one)
          _ ≤ 1 := by
            rw [mul_one]
            exact sub_le_self 1 hα_nonneg

/-- The recursive strong-convex estimating function is bounded above by the canonical
function-space affine combination of `f` and `φ₀` with weight `estimatingWeight α k`. -/
theorem strongConvexEstimatingFunction_upper_bound
    {μ : ℝ}
    {f φ₀ : E → ℝ}
    {y : ℕ → E}
    {α : ℕ → ℝ}
    (hf_strong : StrongConvexOn Set.univ μ f)
    (hf_grad : ∀ k, HasGradientAt f (∇ f (y k)) (y k))
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    strongConvexEstimatingFunction μ f φ₀ y α k ≤ lineMap f φ₀ (estimatingWeight α k) := by
  refine ReasLib.Optimization.EstimatingSequence.upper_bound_of_lineMap_succ
    (φ := strongConvexEstimatingFunction μ f φ₀ y α)
    (m := fun j ↦ quadraticallyRegularizedObjective (gradientAffineModel f (y j)) μ (y j))
    ?_ hα (strongConvexEstimatingFunction_succ μ f φ₀ y α) k
  intro j x
  simpa only [quadraticallyRegularizedObjective_apply, firstOrderTaylorModelAt_apply] using
    hf_strong.lower_tangent_quadratic_of_hasGradientAt
      (y := x) (Set.mem_univ (y j)) (Set.mem_univ x) (hf_grad j)

/-- Every stage of the recursive strong-convex estimating function is bounded above by the
canonical affine combination of `f` and `φ₀` with weight `estimatingWeight α k`. -/
theorem strongConvexEstimatingFunction_upper_bound_apply
    {μ : ℝ}
    {f φ₀ : E → ℝ}
    {y : ℕ → E}
    {α : ℕ → ℝ}
    (hf_strong : StrongConvexOn Set.univ μ f)
    (hf_grad : ∀ k, HasGradientAt f (∇ f (y k)) (y k))
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k x,
      strongConvexEstimatingFunction μ f φ₀ y α k x ≤
        (1 - estimatingWeight α k) * f x + estimatingWeight α k * φ₀ x := by
  intro k x
  simpa only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    strongConvexEstimatingFunction_upper_bound hf_strong hf_grad hα k x

/-- If `f` is differentiable at the sampled points `y_k`, is `μ`-strongly convex on
the ambient real inner-product space `E`, the coefficients satisfy `0 ≤ α_k ≤ 1`, and the
canonical weight sequence
`Real.toNNReal ∘ estimatingWeight α` tends to `0`, then the recursively defined pair
`(φ_k, λ_k)` is an estimating sequence for `f`. The smooth convex case is the specialization
`μ = 0`; the conditions `0 < α_k < 1` and divergence of the partial sums are one
sufficient way to obtain the stated weight-limit hypothesis. -/
-- The quadratic tangent inequality supplies the lower models for the affine recurrence.
-- Its stagewise upper bound combines with the assumed limit of the weights.
theorem strongConvexEstimatingFunction_isEstimatingSequence
    {μ : ℝ}
    {f : E → ℝ}
    (hf_strong : StrongConvexOn Set.univ μ f)
    (φ₀ : E → ℝ)
    (y : ℕ → E)
    (α : ℕ → ℝ)
    (hf_grad : ∀ k, HasGradientAt f (∇ f (y k)) (y k))
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (hweight_tendsto_zero :
      Filter.Tendsto (Real.toNNReal ∘ estimatingWeight α) Filter.atTop (nhds 0)) :
    IsEstimatingSequence f
      (strongConvexEstimatingFunction μ f φ₀ y α)
      (Real.toNNReal ∘ estimatingWeight α) := by
  refine ⟨hweight_tendsto_zero, ?_⟩
  intro k
  -- The limit clause is assumed, so only the stagewise affine upper bound remains.
  simpa only [Function.comp_apply, strongConvexEstimatingFunction_zero,
    Real.coe_toNNReal _ (estimatingWeight_mem_Icc hα k).1] using
    strongConvexEstimatingFunction_upper_bound hf_strong hf_grad hα k
