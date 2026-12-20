/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Monotonicity of linear operators

For a linear operator `T` on a real inner product space, monotonicity means
that `⟪T x, x⟫_ℝ` is nonnegative for every `x`. Strict monotonicity
requires positivity for every nonzero `x`. Strong monotonicity requires
a uniform lower bound `α * ‖x‖ ^ 2` with `α > 0`, and implies strict
monotonicity, which in turn implies monotonicity.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

@[expose] public section

universe u

open scoped InnerProductSpace

namespace LinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A linear operator on a real inner product space is monotone when
`⟪T x, x⟫_ℝ` is nonnegative for every vector `x`. -/
def IsMonotone (T : H →ₗ[ℝ] H) : Prop :=
  ∀ x, 0 ≤ ⟪T x, x⟫_ℝ

/-- A linear operator on a real inner product space is strictly monotone when
`⟪T x, x⟫_ℝ` is strictly positive for every nonzero vector `x`. -/
def IsStrictlyMonotone (T : H →ₗ[ℝ] H) : Prop :=
  ∀ x, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ

/-- A strictly monotone linear operator is monotone. -/
theorem IsStrictlyMonotone.isMonotone {T : H →ₗ[ℝ] H} (hT : T.IsStrictlyMonotone) :
    T.IsMonotone := by
  change ∀ x, 0 ≤ ⟪T x, x⟫_ℝ
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  · exact le_of_lt (hT x hx)

/-- A linear operator `T` on a real inner product space is `α`-strongly monotone if
`α` is positive and `⟪T x, x⟫_ℝ` is at least `α * ‖x‖ ^ 2` for every vector `x`. -/
def IsStronglyMonotone (T : H →ₗ[ℝ] H) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x, α * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ

/-- The parameter of a strongly monotone operator is positive. -/
theorem IsStronglyMonotone.pos {T : H →ₗ[ℝ] H} {α : ℝ} (hT : T.IsStronglyMonotone α) :
    0 < α :=
  hT.1

/-- An `α`-strongly monotone operator satisfies the lower bound `α * ‖x‖ ^ 2`
on its diagonal inner product at every vector `x`. -/
theorem IsStronglyMonotone.ineq {T : H →ₗ[ℝ] H} {α : ℝ} (hT : T.IsStronglyMonotone α)
    (x : H) :
    α * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ :=
  hT.2 x

/-- An `α`-strongly monotone linear operator is strictly monotone. -/
theorem IsStronglyMonotone.isStrictlyMonotone {T : H →ₗ[ℝ] H} {α : ℝ}
    (hT : T.IsStronglyMonotone α) :
    T.IsStrictlyMonotone := by
  change ∀ x, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ
  intro x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : 0 < ‖x‖ ^ 2 := pow_pos hnorm 2
  have hlower : 0 < α * ‖x‖ ^ 2 := mul_pos hT.pos hsq
  exact lt_of_lt_of_le hlower (hT.ineq x)

/-- An `α`-strongly monotone linear operator is monotone. -/
theorem IsStronglyMonotone.isMonotone {T : H →ₗ[ℝ] H} {α : ℝ}
    (hT : T.IsStronglyMonotone α) :
    T.IsMonotone :=
  hT.isStrictlyMonotone.isMonotone

end LinearMap
