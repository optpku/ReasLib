/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Nonnegative equality form

The standard equality form consists of the vectors satisfying `A *ᵥ x = b`
and coordinatewise nonnegativity. Over the reals, intersecting this set with
the condition that a chosen family of coordinates is integral gives the
corresponding mixed-integer feasible set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.14.
-/

public section

open scoped Matrix

namespace LinearProgramming

variable {m n : ℕ}
variable {𝕜 : Type*}

/-- The feasible solutions of the standard equality-form system
`A x = b`, `x ≥ 0`. -/
@[expose] def standardEqualityForm
    [NonUnitalNonAssocSemiring 𝕜] [Preorder 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : Fin m → 𝕜) : Set (Fin n → 𝕜) :=
  {x : Fin n → 𝕜 | A *ᵥ x = b ∧ 0 ≤ x}

/-- Membership in `standardEqualityForm A b` is exactly the system `A *ᵥ x = b` together with
coordinatewise nonnegativity. -/
theorem mem_standardEqualityForm_iff
    [NonUnitalNonAssocSemiring 𝕜] [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜} :
    x ∈ standardEqualityForm A b ↔ A *ᵥ x = b ∧ 0 ≤ x := Iff.rfl

/-- Membership in `standardEqualityForm A b` together with integrality on the coordinates
indexed by `I` is exactly the conjunction of the equality constraints, nonnegativity, and the
indexed integrality conditions. -/
theorem mem_standardEqualityForm_inter_integral_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ standardEqualityForm A b ∩ {x : Fin n → ℝ | ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)} ↔
      A *ᵥ x = b ∧ 0 ≤ x ∧ ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ) := by
  rw [Set.mem_inter_iff, mem_standardEqualityForm_iff]
  constructor
  · rintro ⟨hx, hI⟩
    exact ⟨hx.1, hx.2, hI⟩
  · rintro ⟨hAx, hx_nonneg, hI⟩
    exact ⟨⟨hAx, hx_nonneg⟩, hI⟩

end LinearProgramming
