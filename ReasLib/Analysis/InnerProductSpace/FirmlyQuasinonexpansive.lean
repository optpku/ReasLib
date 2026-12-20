/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Normed.Nonexpansive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxations of firmly quasinonexpansive maps

If `T` is firmly quasinonexpansive, the relaxation `(1 - λ) • x + λ • T x`
at any `λ ≥ 0` satisfies a squared-distance estimate relative to each fixed
point. The estimate subtracts `λ (2 - λ) ‖T x - x‖²` from the original
squared distance. For `0 < λ < 2`, this gives strict decrease whenever
`x` is moved by `T`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 4.
-/

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The displacement from `y` of an affine relaxation at `x` is the displacement
`x - y` plus the relaxation coefficient times the residual `T x - x`. -/
private lemma relaxed_sub_fixedPoint_eq_add_smul_residual {D : Set H} (T : D → H) (lam : ℝ)
    (x y : D) :
    ((1 - lam) • (x : H) + lam • T x) - (y : H) = ((x : H) - y) + lam • (T x - (x : H)) := by
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- For a firmly quasinonexpansive map, the inner product of the displacement from a fixed
point and the residual `T x - x` is at most the negative squared norm of that residual. -/
private lemma inner_le_neg_residual_norm_sq_of_firmly_quasinonexpansive {D : Set H} {T : D → H}
    (hT : IsFirmlyQuasinonexpansiveOn T) (x y : D) (hy : T y = (y : H)) :
    inner ℝ ((x : H) - y) (T x - (x : H)) ≤ -‖T x - (x : H)‖ ^ 2 := by
  -- Expand the firm inequality at `x` and the fixed point `y`.
  have hineq := isFirmlyQuasinonexpansiveOn_iff.mp hT x y hy
  have hexpand :
      ‖T x - (y : H)‖ ^ 2 =
        ‖(x : H) - y‖ ^ 2 + 2 * inner ℝ ((x : H) - y) (T x - (x : H)) +
          ‖T x - (x : H)‖ ^ 2 := by
    -- Rewrite `T x - y` as `(x - y) + (T x - x)` and expand the squared norm.
    rw [show T x - (y : H) = ((x : H) - y) + (T x - (x : H)) by
      abel_nf]
    simpa using norm_add_sq_real ((x : H) - y) (T x - (x : H))
  have hres : ‖(x : H) - T x‖ ^ 2 = ‖T x - (x : H)‖ ^ 2 := by
    -- The two residuals differ only by sign.
    rw [norm_sub_rev]
  -- Cancelling the common `‖x - y‖^2` term yields the desired cross-term bound.
  nlinarith [hineq, hexpand, hres]

/-- The squared distance from an affine relaxation at `x` to `y` is a quadratic in the
relaxation coefficient, with constant term `‖x - y‖²`, linear coefficient
`2 * inner ℝ (x - y) (T x - x)`, and quadratic coefficient `‖T x - x‖²`. -/
private lemma sq_norm_relaxed_sub_fixedPoint_eq {D : Set H} {T : D → H} (lam : ℝ) (x y : D) :
    ‖((1 - lam) • (x : H) + lam • T x) - (y : H)‖ ^ 2 =
      ‖(x : H) - y‖ ^ 2 +
        2 * lam * inner ℝ ((x : H) - y) (T x - (x : H)) +
        lam ^ 2 * ‖T x - (x : H)‖ ^ 2 := by
  -- Express the relaxed displacement in terms of the original displacement and residual.
  rw [relaxed_sub_fixedPoint_eq_add_smul_residual]
  -- Expand `‖u + lam • v‖^2` and normalize the scalar terms.
  rw [norm_add_sq_real]
  rw [real_inner_smul_right]
  rw [show ‖lam • (T x - (x : H))‖ ^ 2 = lam ^ 2 * ‖T x - (x : H)‖ ^ 2 by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
  ring

/-- If `T` is firmly quasinonexpansive on `D`, then every nonnegative
relaxation `x ↦ (1 - λ) • x + λ • T x` satisfies the estimate
`‖((1 - λ) • x + λ • T x) - y‖^2 ≤ ‖x - y‖^2 - λ (2 - λ) ‖T x - x‖^2`
at every fixed point `y` of `T` in `D`. -/
public theorem IsFirmlyQuasinonexpansiveOn.norm_sq_relaxation_sub_fixedPoint_le
    {D : Set H} {T : D → H}
    (hT : IsFirmlyQuasinonexpansiveOn T) {lam : ℝ} (hlam : 0 ≤ lam) (x y : D)
    (hy : T y = (y : H)) :
    ‖((1 - lam) • (x : H) + lam • T x) - (y : H)‖ ^ 2 ≤
      ‖(x : H) - y‖ ^ 2 - lam * (2 - lam) * ‖T x - (x : H)‖ ^ 2 := by
  rw [sq_norm_relaxed_sub_fixedPoint_eq]
  have hinner :=
    inner_le_neg_residual_norm_sq_of_firmly_quasinonexpansive hT x y hy
  have hcross :
      2 * lam * inner ℝ ((x : H) - y) (T x - (x : H)) ≤
        -(2 * lam) * ‖T x - (x : H)‖ ^ 2 := by
    have hscale : 0 ≤ 2 * lam := mul_nonneg (by norm_num) hlam
    calc
      _ ≤ (2 * lam) * (-‖T x - (x : H)‖ ^ 2) := mul_le_mul_of_nonneg_left hinner hscale
      _ = _ := by ring
  nlinarith only [hcross]

end
