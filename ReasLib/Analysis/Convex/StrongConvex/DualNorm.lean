/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex.FirstOrder
public import ReasLib.Analysis.Seminorm.DualNorm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-norm bounds from strong convexity

For a function on a finite-dimensional real inner-product space that is
strongly convex with modulus `μ` relative to a norm `p`, the error above the
tangent model at two differentiability points is at most the squared dual
norm of the gradient difference divided by `2 μ`. That dual norm is at least
`μ` times the primal distance. The pairing of the gradient difference
with the displacement is at most the squared dual norm divided by `μ`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 2.
-/

public section

noncomputable section

open scoped Gradient SeminormDualNorm

universe u

namespace StrongConvexOnWith

section DualNorm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Local instance justification (defeq pin): Mathlib gradient requires completeness, and finite dimensionality over ℝ supplies the completion used in these statement types.
local instance finiteDimensionalComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {f : E → ℝ}

/-- In finite dimension, if `f` is strongly convex on the whole space with modulus `μ`
relative to a separated seminorm `p` and differentiable at `x` and `y`, then `f y`
is bounded above by the tangent model at `x` plus the squared dual norm of the
gradient difference divided by `2 * μ`. -/
-- Subtracting the linear form paired with the gradient at `x` makes `x` a minimizer.
-- The reverse tangent inequality for this translated objective bounds its value gap
-- by a linear dual-norm term minus a quadratic term in the primal displacement.
theorem le_tangent_add_dualNorm_gradient_sub_sq
    (hf_strong : StrongConvexOnWith p μ Set.univ f)
    (x y : E) (_hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    f y ≤ f x + inner ℝ (∇ f x) (y - x) +
      (1 / (2 * μ)) * ‖∇ f x - ∇ f y‖[p,*] ^ 2 := by
  have hμ : 0 < μ := hf_strong.2.1
  -- Start from the lower tangent inequality at base point `y`.
  have hlower :=
    StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt (hf := hf_strong)
      (x := y) (y := x) (g := ∇ f y) (by trivial) (by trivial) hy.hasGradientAt
  -- Control the residual pairing by dual Cauchy.
  have hinner :
      inner ℝ (∇ f x - ∇ f y) (x - y) ≤
        ‖∇ f x - ∇ f y‖[p,*] * p (x - y) :=
    Seminorm.inner_le_dualNorm_mul p (x - y) (∇ f x - ∇ f y)
  let a : ℝ := ‖∇ f x - ∇ f y‖[p,*]
  let s : ℝ := p (x - y)
  -- Complete the square in the scalar variables `a` and `s`.
  have hsquare : 0 ≤ (a - μ * s) ^ 2 := sq_nonneg (a - μ * s)
  have htwoμ_pos : 0 < 2 * μ := by
    positivity
  have hscaled : (2 * μ) * (a * s - (μ / 2) * s ^ 2) ≤ a ^ 2 := by
    nlinarith [hsquare]
  have hscalar :
      a * s - (μ / 2) * s ^ 2 ≤ (1 / (2 * μ)) * a ^ 2 := by
    calc
      a * s - (μ / 2) * s ^ 2 ≤ a ^ 2 / (2 * μ) :=
        (le_div_iff₀ htwoμ_pos).2 (by simpa only [mul_comm] using hscaled)
      _ = (1 / (2 * μ)) * a ^ 2 := by ring
  have hestimate :
      inner ℝ (∇ f x - ∇ f y) (x - y) - (μ / 2) * (p (x - y)) ^ 2 ≤
        (1 / (2 * μ)) * ‖∇ f x - ∇ f y‖[p,*] ^ 2 := by
    calc
      inner ℝ (∇ f x - ∇ f y) (x - y) - (μ / 2) * (p (x - y)) ^ 2
          ≤ ‖∇ f x - ∇ f y‖[p,*] * p (x - y) - (μ / 2) * (p (x - y)) ^ 2 := by
            linarith
      _ ≤ (1 / (2 * μ)) * ‖∇ f x - ∇ f y‖[p,*] ^ 2 := by
            simpa [a, s] using hscalar
  have hxswap : inner ℝ (∇ f x) (y - x) = -inner ℝ (∇ f x) (x - y) := by
    have hvec : y - x = -(x - y) := by
      abel
    rw [hvec, inner_neg_right]
  have hlin :
      inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f x - ∇ f y) (x - y) =
        -inner ℝ (∇ f y) (x - y) := by
    rw [inner_sub_left, hxswap]
    ring
  have hrew :
      f y ≤ f x + inner ℝ (∇ f x) (y - x) +
        (inner ℝ (∇ f x - ∇ f y) (x - y) - (μ / 2) * (p (x - y)) ^ 2) := by
    -- Rewrite the base-point gradient term from `∇ f y` to `∇ f x`.
    nlinarith [hlower, hlin]
  exact hrew.trans <| by
    gcongr

/-- For a function that is `μ`-strongly convex relative to a separated seminorm `p` on a
finite-dimensional real inner-product space, the dual norm of the gradient difference at two
differentiability points dominates `μ` times their `p`-distance. -/
theorem mul_seminorm_sub_le_dualNorm_gradient_sub
    (hf_strong : StrongConvexOnWith p μ Set.univ f)
    (x y : E) (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    μ * p (x - y) ≤ ‖∇ f x - ∇ f y‖[p,*] := by
  by_cases hxy : x = y
  · subst y
    simpa using p.dualNorm_nonneg (0 : E)
  · have hp_pos : 0 < p (x - y) := p.map_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hlower := hf_strong.mul_seminorm_sub_sq_le_inner_gradient_sub x y hx hy
    have hupper := p.inner_le_dualNorm_mul (x - y) (∇ f x - ∇ f y)
    apply (mul_le_mul_iff_left₀ hp_pos).mp
    simpa only [pow_two, mul_assoc] using hlower.trans hupper

/-- For a function that is `μ`-strongly convex relative to a separated seminorm `p` on a
finite-dimensional real inner-product space, the gradient-displacement pairing at two
differentiability points is at most the squared dual norm of the gradient difference
divided by `μ`. -/
-- The same pairing bound can be seen by adding the two tangent upper bounds
-- with the endpoints in opposite orders.
theorem inner_gradient_sub_le_dualNorm_gradient_sub_sq
    (hf_strong : StrongConvexOnWith p μ Set.univ f)
    (x y : E) (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    inner ℝ (∇ f x - ∇ f y) (x - y) ≤
      (1 / μ) * ‖∇ f x - ∇ f y‖[p,*] ^ 2 := by
  let g := ∇ f x - ∇ f y
  have hp_le : p (x - y) ≤ ‖g‖[p,*] / μ :=
    (le_div_iff₀ hf_strong.2.1).2 (by
      simpa only [mul_comm] using hf_strong.mul_seminorm_sub_le_dualNorm_gradient_sub x y hx hy)
  calc
    inner ℝ g (x - y) ≤ ‖g‖[p,*] * p (x - y) := p.inner_le_dualNorm_mul (x - y) g
    _ ≤ ‖g‖[p,*] * (‖g‖[p,*] / μ) := mul_le_mul_of_nonneg_left hp_le (p.dualNorm_nonneg g)
    _ = (1 / μ) * ‖g‖[p,*] ^ 2 := by ring

end DualNorm

end StrongConvexOnWith
