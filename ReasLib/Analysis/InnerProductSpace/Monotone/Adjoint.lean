/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith

/-!
# Adjoint criteria for monotone linear maps

A bounded linear endomorphism of a real Hilbert space is monotone exactly when
its adjoint is monotone, or equivalently when its sum with the adjoint is
monotone. The module also proves monotonicity of the two products with the
adjoint and of skew-adjoint maps.

A monotone endomorphism and its adjoint have the same kernel and the same
closure of their ranges.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

public section

open scoped InnerProduct InnerProductSpace

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem inner_adjoint_self_eq (A : H →L[ℝ] H) (x : H) :
    ⟪(A†) x, x⟫_ℝ = ⟪A x, x⟫_ℝ :=
  (adjoint_inner_left A x x).trans (real_inner_comm (A x) x)

/-- A bounded endomorphism of a real Hilbert space is monotone if and only if its sum with
its adjoint is monotone. The sum doubles the diagonal quadratic form. -/
theorem isMonotone_iff_add_adjoint_isMonotone (A : H →L[ℝ] H) :
    A.toLinearMap.IsMonotone ↔ (A + A†).toLinearMap.IsMonotone := by
  have hquad (x : H) : ⟪(A + A†) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + ⟪A x, x⟫_ℝ := by
    rw [show (A + A†) x = A x + (A†) x by rfl, inner_add_left, inner_adjoint_self_eq]
  change (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) ↔ ∀ x, 0 ≤ ⟪(A + A†) x, x⟫_ℝ
  constructor
  · intro h x
    rw [hquad]
    exact add_nonneg (h x) (h x)
  · intro h x
    have hx := h x
    rw [hquad] at hx
    linarith only [hx]

/-- A bounded endomorphism of a real Hilbert space is monotone if and only if its adjoint
is monotone, since the adjoint has the same diagonal quadratic form. -/
theorem isMonotone_iff_adjoint_isMonotone (A : H →L[ℝ] H) :
    A.toLinearMap.IsMonotone ↔ A†.toLinearMap.IsMonotone := by
  change (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) ↔ ∀ x, 0 ≤ ⟪(A†) x, x⟫_ℝ
  simp only [inner_adjoint_self_eq]

/-- For a bounded endomorphism `A` of a real Hilbert space, `A† * A` is monotone.
Its diagonal quadratic form is the squared norm of `A x`. -/
theorem isMonotone_adjoint_mul_self (A : H →L[ℝ] H) :
    (A† * A).toLinearMap.IsMonotone := by
  simpa only [ContinuousLinearMap.mul_def] using
    (isPositive_adjoint_comp_self A).toLinearMap.isMonotone

/-- For a bounded endomorphism `A` of a real Hilbert space, `A * A†` is monotone.
Its diagonal quadratic form is the squared norm of `A† x`. -/
theorem isMonotone_self_mul_adjoint (A : H →L[ℝ] H) :
    (A * A†).toLinearMap.IsMonotone := by
  simpa only [ContinuousLinearMap.mul_def] using
    (isPositive_self_comp_adjoint A).toLinearMap.isMonotone

/-- Subtracting the adjoint from a bounded endomorphism on a real Hilbert space yields
a monotone operator whose diagonal quadratic form vanishes. -/
theorem isMonotone_sub_adjoint (A : H →L[ℝ] H) :
    (A - A†).toLinearMap.IsMonotone := by
  intro x
  change 0 ≤ ⟪(A - A†) x, x⟫_ℝ
  rw [show (A - A†) x = A x - (A†) x by rfl, inner_sub_left, inner_adjoint_self_eq, sub_self]

/-- A bounded endomorphism `A` of a real Hilbert space with `A† = -A` is monotone,
since its diagonal quadratic form vanishes. -/
theorem isMonotone_of_adjoint_eq_neg (A : H →L[ℝ] H) (hA : A.adjoint = -A) :
    A.toLinearMap.IsMonotone := by
  intro x
  change 0 ≤ ⟪A x, x⟫_ℝ
  have hx := inner_adjoint_self_eq A x
  rw [hA, show (-A) x = -(A x) by rfl, inner_neg_left] at hx
  linarith only [hx]

/-- Subtracting a bounded endomorphism from its adjoint on a real Hilbert space yields
a monotone operator whose diagonal quadratic form vanishes. -/
theorem isMonotone_adjoint_sub (A : H →L[ℝ] H) :
    (A† - A).toLinearMap.IsMonotone := by
  intro x
  change 0 ≤ ⟪(A† - A) x, x⟫_ℝ
  rw [show (A† - A) x = (A†) x - A x by rfl, inner_sub_left, inner_adjoint_self_eq, sub_self]

/-- The kernel of a monotone bounded endomorphism of a real Hilbert space is contained in
the kernel of its adjoint. Along any line parallel to a kernel vector, monotonicity makes
the resulting affine quadratic-form value nonnegative for every real parameter, so its
slope vanishes. This makes the kernel vector orthogonal to the range. -/
private theorem ker_le_adjoint_ker_of_isMonotone
    (A : H →L[ℝ] H) (hA : A.toLinearMap.IsMonotone) :
    A.ker ≤ A†.ker := by
  rw [← A.orthogonal_range]
  intro x hx
  refine (Submodule.mem_orthogonal' A.range x).2 ?_
  rintro _ ⟨y, rfl⟩
  change ⟪x, A y⟫_ℝ = 0
  rw [real_inner_comm (A y) x]
  by_contra hxy
  have hx0 : A x = 0 := LinearMap.mem_ker.mp hx
  let t : ℝ := -(⟪A y, y⟫_ℝ + 1) / ⟪A y, x⟫_ℝ
  have hline : A (y + t • x) = A y := by
    rw [map_add, map_smul, hx0, smul_zero, add_zero]
  have ht := hA (y + t • x)
  change 0 ≤ ⟪A (y + t • x), y + t • x⟫_ℝ at ht
  rw [hline, inner_add_right, inner_smul_right] at ht
  have hmul : t * ⟪A y, x⟫_ℝ = -(⟪A y, y⟫_ℝ + 1) :=
    div_mul_cancel₀ _ hxy
  rw [hmul] at ht
  linarith only [ht]

/-- A monotone bounded endomorphism of a real Hilbert space has the same kernel as its
adjoint. The adjoint has the same diagonal quadratic form, so both operators are monotone
and each kernel is contained in the other. -/
theorem ker_eq_adjoint_ker_of_isMonotone
    (A : H →L[ℝ] H) (hA : A.toLinearMap.IsMonotone) :
    A.ker = A†.ker := by
  refine le_antisymm (ker_le_adjoint_ker_of_isMonotone A hA) ?_
  have hAadj := (isMonotone_iff_adjoint_isMonotone A).mp hA
  simpa only [adjoint_adjoint] using ker_le_adjoint_ker_of_isMonotone (A†) hAadj

/-- For a monotone bounded endomorphism of a real Hilbert space, the operator and its
adjoint have equal kernels and equal topological closures of their ranges. Taking
orthogonal complements of the equal kernels gives equality of the range closures. -/
theorem ker_eq_adjoint_ker_and_closure_range_eq_of_isMonotone
    (A : H →L[ℝ] H) (hA : A.toLinearMap.IsMonotone) :
    A.ker = A†.ker ∧
      A.range.topologicalClosure = A†.range.topologicalClosure := by
  have hker := ker_eq_adjoint_ker_of_isMonotone A hA
  have hker_orthogonal := congrArg (fun K : Submodule ℝ H ↦ Kᗮ) hker
  refine ⟨hker, ?_⟩
  simpa only [orthogonal_ker, adjoint_adjoint] using hker_orthogonal.symm

end ContinuousLinearMap
