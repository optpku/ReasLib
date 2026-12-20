/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance

/-!
# Dikin ellipsoids

The open and closed Dikin ellipsoids centered at a point bound the
displacement from that point in the Hessian local norm. Membership compares
the square root of the Hessian quadratic form with the radius. For a
nonnegative radius the closed condition can be written as a quadratic
bound by the squared radius. The strict quadratic criterion is given
when the quadratic form of the displacement is also nonnegative.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

universe u

namespace ConvexAnalysis

open scoped ConvexAnalysis.HessianLocalNorm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The open Dikin ellipsoid of `f` centered at `x` with radius `r` is the open ball in the
Hessian local norm at `x`. -/
@[expose] def openDikinEllipsoid (f : E → ℝ) (x : E) (r : ℝ) : Set E :=
  {y | ‖y - x‖[f; x] < r}

/-- The Dikin ellipsoid of `f` at `x` with radius `r` is the closed ball in
the Hessian local norm at `x`. -/
@[expose] def dikinEllipsoid (f : E → ℝ) (x : E) (r : ℝ) : Set E :=
  {y | ‖y - x‖[f; x] ≤ r}

end ConvexAnalysis

namespace DikinEllipsoidNotation

/-- Textbook notation for the open Dikin ellipsoid centered at `x` with radius `r` for the
ambient objective `f`. -/
scoped notation:max "W⁰[" f "; " x "](" r ")" => ConvexAnalysis.openDikinEllipsoid f x r

/-- Textbook notation for the closed Dikin ellipsoid centered at `x` with radius `r` for the
ambient objective `f`. -/
scoped notation:max "W[" f "; " x "](" r ")" => ConvexAnalysis.dikinEllipsoid f x r

end DikinEllipsoidNotation

namespace ConvexAnalysis

open scoped ConvexAnalysis.HessianLocalNorm DikinEllipsoidNotation

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open scoped DikinEllipsoidNotation

/-- Membership in `W⁰[f; x](r)` is exactly the strict local-norm inequality
`‖y - x‖[f; x] < r`. -/
@[simp] theorem mem_openDikinEllipsoid_iff
    (f : E → ℝ) (x y : E) (r : ℝ) :
    y ∈ W⁰[f; x](r) ↔ ‖y - x‖[f; x] < r :=
  Iff.rfl

/-- Membership in `W⁰[f; x](r)` compares the square root of the Hessian quadratic form
of the displacement with the radius. -/
theorem mem_openDikinEllipsoid_iff_sqrt_hessian
    (f : E → ℝ) (x y : E) (r : ℝ) :
    y ∈ W⁰[f; x](r) ↔
      Real.sqrt (inner ℝ (y - x) (hessian f x (y - x))) < r := by
  simp [openDikinEllipsoid, hessianLocalNorm_def]

/-- If the Hessian quadratic form of the displacement and the radius are nonnegative,
membership in `W⁰[f; x](r)` is equivalent to the strict quadratic bound
`⟪∇² f(x) (y - x), y - x⟫ < r²`. -/
theorem mem_openDikinEllipsoid_iff_hessian_quadratic_lt_sq
    (f : E → ℝ) (x y : E) {r : ℝ}
    (hquad_nonneg : 0 ≤ inner ℝ (y - x) (hessian f x (y - x))) (hr : 0 ≤ r) :
    y ∈ W⁰[f; x](r) ↔
      inner ℝ (y - x) (hessian f x (y - x)) < r ^ (2 : ℕ) := by
  rw [mem_openDikinEllipsoid_iff_sqrt_hessian]
  simpa using (Real.sqrt_lt hquad_nonneg hr)

/-- Membership in `W[f; x](r)` is exactly the closed local-norm inequality
`‖y - x‖[f; x] ≤ r`. -/
@[simp] theorem mem_dikinEllipsoid_iff
    (f : E → ℝ) (x y : E) (r : ℝ) :
    y ∈ W[f; x](r) ↔ ‖y - x‖[f; x] ≤ r :=
  Iff.rfl

/-- Membership in `W[f; x](r)` compares the square root of the Hessian quadratic form
of the displacement with the radius. -/
theorem mem_dikinEllipsoid_iff_sqrt_hessian
    (f : E → ℝ) (x y : E) (r : ℝ) :
    y ∈ W[f; x](r) ↔
      Real.sqrt (inner ℝ (y - x) (hessian f x (y - x))) ≤ r := by
  simp [dikinEllipsoid, hessianLocalNorm_def]

/-- For a nonnegative radius, membership in `W[f; x](r)` is equivalent to the quadratic bound
`⟪∇² f(x) (y - x), y - x⟫ ≤ r²`. This also holds for negative quadratic values,
whose real square roots are zero. -/
theorem mem_dikinEllipsoid_iff_hessian_quadratic_le_sq
    (f : E → ℝ) (x y : E) {r : ℝ} (hr : 0 ≤ r) :
    y ∈ W[f; x](r) ↔
      inner ℝ (y - x) (hessian f x (y - x)) ≤ r ^ (2 : ℕ) := by
  rw [mem_dikinEllipsoid_iff_sqrt_hessian]
  exact Real.sqrt_le_left hr

end ConvexAnalysis
