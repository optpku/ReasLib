/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalent barrier parameter bounds

When the Hessian at a point is positive semidefinite, the barrier inequality
`2⟪∇F(x), u⟫ - ⟪u, ∇²F(x)u⟫ ≤ ν` for all directions is equivalent to
bounding the squared gradient pairing by `ν` times the Hessian quadratic
form. This is also `ν` times the squared local Hessian norm. The equivalence
follows by scaling each direction and comparing a scalar quadratic with `ν`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

open scoped Gradient ConvexAnalysis.HessianLocalNorm

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsSelfConcordantBarrierOnWith

/-- Scaling a direction in the barrier expression scales the gradient term linearly
and the Hessian term quadratically. -/
private theorem barrier_expression_smul
    {F : E → ℝ} {x u : E} (t : ℝ) :
    2 * inner ℝ (∇ F x) (t • u) - inner ℝ (t • u) (hessian F x (t • u)) =
      2 * t * inner ℝ (∇ F x) u - t ^ (2 : ℕ) * inner ℝ u (hessian F x u) := by
  -- Pull the scalar through the gradient pairing and the Hessian quadratic form.
  simp [inner_smul_left, inner_smul_right, pow_two,
    mul_comm, mul_left_comm, mul_assoc]

/-- A scalar quadratic family bounded above by `μ` forces the
discriminant-style estimate `a² ≤ μ b`. -/
private theorem sq_le_mul_of_barrier_line_family
    {a b μ : ℝ} (hb : 0 ≤ b)
    (hline : ∀ t : ℝ, 2 * t * a - t ^ (2 : ℕ) * b ≤ μ) :
    a ^ (2 : ℕ) ≤ μ * b := by
  by_cases hb0 : b = 0
  · -- When the quadratic term vanishes, the linear family can stay bounded above only if `a = 0`.
    by_cases ha0 : a = 0
    · simp [ha0, hb0]
    · let t : ℝ := (|μ| + 1) / (2 * a)
      have ht_eval : 2 * t * a - t ^ (2 : ℕ) * b = |μ| + 1 := by
        dsimp [t]
        rw [hb0]
        field_simp [ha0]
        ring
      have hbound : |μ| + 1 ≤ μ := by
        simpa [ht_eval] using hline t
      have habs : μ < |μ| + 1 := by
        exact lt_of_le_of_lt (le_abs_self μ) (lt_add_of_pos_right _ zero_lt_one)
      exfalso
      exact (not_le_of_gt habs) hbound
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hspecial := hline (a / b)
    have hmul : b * (2 * (a / b) * a - (a / b) ^ (2 : ℕ) * b) ≤ b * μ :=
      mul_le_mul_of_nonneg_left hspecial hb
    have hsimplified : a ^ (2 : ℕ) ≤ b * μ := by
      field_simp [hb_pos.ne'] at hmul
      nlinarith
    simpa [mul_comm] using hsimplified

/-- For nonnegative `s` and `ν`, the squared estimate `a² ≤ ν s²` implies the
affine-quadratic bound `2 a - s² ≤ ν`. -/
private theorem barrier_line_of_sq_le_mul
    {a s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (hsq : a ^ (2 : ℕ) ≤ ν * s ^ (2 : ℕ)) :
    2 * a - s ^ (2 : ℕ) ≤ ν := by
  -- Compare `4 a²` to `(ν + s²)²` using the nonnegative square `(ν - s²)²`.
  have haux : 4 * a ^ (2 : ℕ) ≤ (ν + s ^ (2 : ℕ)) ^ (2 : ℕ) := by
    nlinarith [hsq, sq_nonneg (ν - s ^ (2 : ℕ))]
  have hsum_nonneg : 0 ≤ ν + s ^ (2 : ℕ) := add_nonneg hν (pow_nonneg hs _)
  nlinarith [haux, hsum_nonneg]

/-- At a point with positive semidefinite Hessian, the barrier inequality is
equivalent to the gradient-square estimate against the raw Hessian quadratic form. -/
theorem gradient_sq_le_mul_hessian_iff_barrier_bound
    {F : E → ℝ} {x : E} {μ : NNReal} (hPos : (hessian F x).IsPositive) :
    (∀ u : E,
      2 * inner ℝ (∇ F x) u - inner ℝ u (hessian F x u) ≤ (μ : ℝ)) ↔
      ∀ u : E,
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤
          (μ : ℝ) * inner ℝ u (hessian F x u) := by
  constructor
  · intro hbound u
    -- Scale the direction by `t` and apply the scalar discriminant estimate.
    have hb : 0 ≤ inner ℝ u (hessian F x u) := by
      simpa [real_inner_comm] using hPos.inner_nonneg_right u
    have hline :
        ∀ t : ℝ,
          2 * t * inner ℝ (∇ F x) u - t ^ (2 : ℕ) * inner ℝ u (hessian F x u) ≤ (μ : ℝ) := by
      intro t
      have htu := hbound (t • u)
      rw [barrier_expression_smul] at htu
      exact htu
    simpa using sq_le_mul_of_barrier_line_family hb hline
  · intro hsq u
    -- Recover the original affine-quadratic inequality by rewriting the Hessian term as a square.
    let s : ℝ := Real.sqrt (inner ℝ u (hessian F x u))
    have hs_nonneg : 0 ≤ s := by
      exact Real.sqrt_nonneg _
    have hb : 0 ≤ inner ℝ u (hessian F x u) := by
      simpa [real_inner_comm] using hPos.inner_nonneg_right u
    have hsq' :
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤ (μ : ℝ) * s ^ (2 : ℕ) := by
      simpa [s, Real.sq_sqrt hb] using hsq u
    have hμ : 0 ≤ (μ : ℝ) := μ.2
    have hline := barrier_line_of_sq_le_mul hs_nonneg hμ hsq'
    simpa [s, Real.sq_sqrt hb] using hline

end IsSelfConcordantBarrierOnWith

/-- At a point `x` where the Hessian of `F` is positive semidefinite, the barrier bound
`2 ⟪∇ F(x), u⟫ - ⟪u, ∇² F(x)u⟫ ≤ ν` in every direction `u` is equivalent to bounding
the squared gradient pairing by `ν` times the squared Hessian local norm in every direction.
The Hessian positivity ensures the square of the local norm recovers the Hessian quadratic form. -/
theorem barrier_parameter_bound_iff_gradient_inner_sq_le
    {F : E → ℝ} {ν : NNReal} {x : E} (hPos : (hessian F x).IsPositive) :
    (∀ u : E,
      2 * inner ℝ (∇ F x) u - inner ℝ u (hessian F x u) ≤ (ν : ℝ)) ↔
      ∀ u : E,
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤
          (ν : ℝ) * ‖u‖[F; x] ^ (2 : ℕ) := by
  refine (IsSelfConcordantBarrierOnWith.gradient_sq_le_mul_hessian_iff_barrier_bound
    (μ := ν) hPos).trans (forall_congr' fun u ↦ ?_)
  have hsq : ‖u‖[F; x] ^ (2 : ℕ) = inner ℝ u (hessian F x u) :=
    ConvexAnalysis.sigmaThree_eq_inner_hessian F x u (hPos.inner_nonneg_right u)
  rw [hsq]
