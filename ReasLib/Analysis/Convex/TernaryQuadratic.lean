/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A convex ternary quadratic

The module defines a quadratic on real Euclidean three-space and writes it as
the square of `x₀ - x₁ + x₂` plus twice the square of `x₁ + 2x₂`.
Each summand is a nonnegative multiple of the square of a linear form, so the
quadratic is convex on the whole space.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

namespace ReasLib.Analysis.Convex

/-- The ternary quadratic with diagonal coefficients 1, 3, and 9 and mixed coefficients
−2, 6, and 2 for `x₀x₁`, `x₁x₂`, and `x₂x₀`, respectively. -/
@[expose] public noncomputable def ternaryQuadratic (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + 3 * x 1 ^ 2 + 9 * x 2 ^ 2 - 2 * x 0 * x 1 + 6 * x 1 * x 2 + 2 * x 2 * x 0

/-- The ternary quadratic is the sum of the square of the linear form `x₀ - x₁ + x₂`
and twice the square of `x₁ + 2x₂`. -/
public lemma ternaryQuadratic_eq_sum_squares (x : EuclideanSpace ℝ (Fin 3)) :
    ternaryQuadratic x = (x 0 - x 1 + x 2) ^ (2 : ℕ) + 2 * (x 1 + 2 * x 2) ^ (2 : ℕ) := by
  -- Expanding the two squares reproduces the original quadratic exactly.
  unfold ternaryQuadratic
  ring

/-- The weighted sum-of-squares identity in the `WithLp` coordinates used by the projections. -/
private lemma ternaryQuadratic_eq_sum_squares_ofLp (x : EuclideanSpace ℝ (Fin 3)) :
    ternaryQuadratic x =
      (x.ofLp 0 - x.ofLp 1 + x.ofLp 2) ^ (2 : ℕ) + 2 * (x.ofLp 1 + 2 * x.ofLp 2) ^ (2 : ℕ) := by
  -- The `EuclideanSpace` coordinates and `ofLp` coordinates are definitionally the same.
  simpa using ternaryQuadratic_eq_sum_squares x

/-- The ternary quadratic equals the weighted sum of squared linear forms as a function
on Euclidean space. -/
private lemma ternaryQuadratic_as_sum_squares_ofLp :
    ternaryQuadratic =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ (x.ofLp 0 - x.ofLp 1 + x.ofLp 2) ^ (2 : ℕ) +
        2 * (x.ofLp 1 + 2 * x.ofLp 2) ^ (2 : ℕ) := by
  -- Packaging the pointwise identity as a function equality lets the final `simpa` rewrite the
  -- target `ConvexOn` statement directly.
  funext x
  exact ternaryQuadratic_eq_sum_squares_ofLp x

/-- The square of a real linear form is convex on its whole domain. -/
private lemma convexOn_sq_comp_linearMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun x ↦ (L x) ^ (2 : ℕ)) := by
  -- Pull the convex scalar square back along the linear form.
  simpa only [Set.preimage_univ, Function.comp_def] using
    (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).comp_linearMap L

/-- The ternary quadratic is convex on all of Euclidean three-space. -/
public theorem convexOn_ternaryQuadratic :
    ConvexOn ℝ Set.univ ternaryQuadratic := by
  let L₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    EuclideanSpace.projₗ 0 - EuclideanSpace.projₗ 1 + EuclideanSpace.projₗ 2
  let L₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    EuclideanSpace.projₗ 1 + (2 : ℝ) • EuclideanSpace.projₗ 2
  have hsq₁ : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (L₁ x) ^ (2 : ℕ)) :=
    convexOn_sq_comp_linearMap L₁
  have hsq₂ : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (L₂ x) ^ (2 : ℕ)) :=
    convexOn_sq_comp_linearMap L₂
  have hscaled : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * (L₂ x) ^ (2 : ℕ)) := by
    -- Scaling a convex function by a nonnegative constant preserves convexity.
    simpa [smul_eq_mul] using (ConvexOn.smul (c := (2 : ℝ)) (by norm_num) hsq₂)
  have hsum :
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (L₁ x) ^ (2 : ℕ) + 2 * (L₂ x) ^ (2 : ℕ)) :=
    hsq₁.add hscaled
  -- Rewriting the quadratic as that sum of squares completes the proof.
  rw [ternaryQuadratic_as_sum_squares_ofLp]
  simpa [L₁, L₂, EuclideanSpace.projₗ, smul_eq_mul] using hsum

end ReasLib.Analysis.Convex
