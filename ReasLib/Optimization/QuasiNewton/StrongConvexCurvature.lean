/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.QuasiNewton.Secant
import Mathlib.Tactic.Positivity

/-!
# Secant curvature from strong convexity

For a differentiable function on a real Hilbert space with positive
strong convexity modulus `m`, the inner product of a step `s` with its
gradient increment is at least `m ‖s‖²`. Every nonzero step therefore
satisfies the strict secant curvature condition. In Euclidean space the
same inequality gives positivity of the coordinate dot product.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open scoped Gradient
open InnerProductSpace

namespace QuasiNewton

section

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/-- If `f` is globally strongly convex on a real Hilbert space with positive modulus `m`
and has gradient `∇ f x` at every point `x`, then every nonzero step `sk` from `xk` and its
gradient increment satisfy the secant curvature condition. -/
theorem curvature_of_strongConvex
    (f : Point → ℝ) (m : ℝ) (xk sk : Point)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x)
    (hsk : sk ≠ 0) :
    satisfiesCurvatureCondition sk (∇ f (xk + sk) - ∇ f xk) := by
  rw [satisfiesCurvatureCondition]
  have hmono := hStrong.gradientStrongMonotone_univ h_hasGradient (xk + sk) xk
  have hbound : m * ‖sk‖ ^ (2 : ℕ) ≤ inner ℝ sk (∇ f (xk + sk) - ∇ f xk) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmono
  have hmul_pos : 0 < m * ‖sk‖ ^ (2 : ℕ) := by
    have hnorm_pos : 0 < ‖sk‖ := norm_pos_iff.mpr hsk
    positivity
  exact lt_of_lt_of_le hmul_pos hbound

end

/-- If `f` is globally strongly convex on real Euclidean space with positive modulus `m`
and has gradient `∇ f x` at every point `x`, then the dot product of the gradient increment
`∇ f (xk + sk) - ∇ f xk` with any nonzero step `sk` is strictly positive. -/
theorem dotProduct_pos_of_strongConvex {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ) (xk sk : EuclideanSpace ℝ (Fin n))
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (h_hasGradient : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt f (∇ f x) x)
    (hsk : sk ≠ 0) :
    0 < dotProduct (∇ f (xk + sk) - ∇ f xk) sk := by
  have hcurvature : 0 < dotProduct sk (∇ f (xk + sk) - ∇ f xk) :=
    satisfiesCurvatureCondition_iff_dotProduct_pos.mp <|
      curvature_of_strongConvex f m xk sk hm hStrong h_hasGradient hsk
  simpa [dotProduct_comm] using hcurvature

end QuasiNewton
