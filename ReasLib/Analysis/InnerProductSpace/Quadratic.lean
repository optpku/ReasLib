/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Quadratic identities in real inner product spaces

The squared norm of an affine combination differs from the affine combination of
the squared norms by a weighted squared distance. The module defines
`standardQuadratic`, half the squared norm, and expands translated
and scaled squared distances into a constant, an inner-product term, and a
quadratic term. These identities also give an expansion for a forward step.

A linear endomorphism `P` induces the quadratic form
`u ↦ ⟪u, P u⟫_ℝ`, whose value scales by the square of the input scalar.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 2.
* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 10 and 15.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

@[expose] public section

universe u

/-- In a real inner product space, the squared norm of an affine combination plus the
weighted squared distance equals the corresponding affine combination of squared norms,
for every real coefficient `α` and its complement `1 - α`. -/
theorem InnerProductSpace.norm_sq_affine_combination
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (α : ℝ) :
    ‖α • x + (1 - α) • y‖ ^ 2 + α * (1 - α) * ‖x - y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The standard quadratic function on a real inner-product space. -/
noncomputable def standardQuadratic {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)

/-- The standard quadratic function evaluates to half the squared norm. -/
@[simp] theorem standardQuadratic_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    standardQuadratic x = (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
  -- Unfolding the definition makes both sides judgmentally equal.
  rfl

/-- Translating the base point in a half squared norm separates its affine and quadratic terms. -/
theorem InnerProductSpace.half_norm_sub_sq_translate
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u y : E) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
        (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
  have hyx : y - x = (y - u) + (u - x) := by abel
  have hsq :
      ‖y - x‖ ^ (2 : ℕ) =
        ‖y - u‖ ^ (2 : ℕ) + ‖u - x‖ ^ (2 : ℕ) +
          2 * inner ℝ (y - u) (u - x) := by
    rw [hyx, norm_add_sq_real]
    ring
  nlinarith [hsq, real_inner_comm (u - x) (y - u)]

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared distance to `xk - α • gradk` expands into the squared distance to `xk`,
the gradient pairing term, and the squared norm of the shift, for any real scalar `α`. -/
lemma forward_shift_norm_sq_expansion
    (xk x gradk : E) (α : ℝ) :
    ‖x - (xk - α • gradk)‖ ^ (2 : ℕ) =
      ‖x - xk‖ ^ (2 : ℕ) + 2 * α * inner ℝ gradk (x - xk) + ‖α • gradk‖ ^ (2 : ℕ) := by
  -- Rewrite the shifted difference into the sum used by `norm_add_sq_real`.
  calc
    ‖x - (xk - α • gradk)‖ ^ (2 : ℕ) = ‖(x - xk) + α • gradk‖ ^ (2 : ℕ) := by
      congr 1
      abel
    _ = ‖x - xk‖ ^ (2 : ℕ) + inner ℝ (x - xk) (α • gradk) * 2 + ‖α • gradk‖ ^ (2 : ℕ) := by
      -- This is the standard real inner-product norm expansion.
      simpa [mul_comm] using norm_add_sq_real (x - xk) (α • gradk)
    _ = ‖x - xk‖ ^ (2 : ℕ) + 2 * α * inner ℝ gradk (x - xk) + ‖α • gradk‖ ^ (2 : ℕ) := by
      -- Expand the squared norm and rewrite the inner product into the textbook orientation.
      rw [real_inner_smul_right, real_inner_comm]
      ring

end

/-- The quadratic form induced by a linear endomorphism `P`, mapping `u` to
`⟪u, P u⟫`. -/
public noncomputable def quadraticPenaltyOfLinearMap
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ E).compl₂ P)

/-- Evaluation of the quadratic form induced by `P` is the inner product `⟪u, P u⟫`. -/
@[simp] public theorem quadraticPenaltyOfLinearMap_apply
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (u : E) :
    quadraticPenaltyOfLinearMap P u = inner ℝ u (P u) :=
  rfl

/-- Scaling the input of an induced quadratic form scales its value quadratically. -/
@[simp] public theorem quadraticPenaltyOfLinearMap_smul
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (t : ℝ) (u : E) :
    quadraticPenaltyOfLinearMap P (t • u) = t ^ (2 : ℕ) * quadraticPenaltyOfLinearMap P u := by
  simp [quadraticPenaltyOfLinearMap_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A real multiple of half the squared distance to `c` expands about `y` into its value at
`y`, the real inner-product cross term, and the scaled squared displacement from `y`. -/
theorem centered_quadratic_expand_about_point
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ)
    (x y c : E) :
    (γ / 2) * ‖x - c‖ ^ (2 : ℕ) =
      (γ / 2) * ‖y - c‖ ^ (2 : ℕ) +
        γ * inner ℝ (x - y) (y - c) +
        (γ / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  have h := congrArg (fun t : ℝ ↦ γ * t)
    (InnerProductSpace.half_norm_sub_sq_translate c y x)
  rw [real_inner_comm (x - y) (y - c)] at h
  nlinarith only [h]
