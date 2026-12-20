/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Linearity and affine equality constraints

The composition of linear functions is linear, and a function between semimodules
is linear exactly when it preserves every binary linear combination.

An affine map `x ↦ A x + b` preserves binary combinations whose coefficients sum
to one. Given its values at two points, `affineConstraint_combo_eq` computes its
value at their affine combination.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 1 and 3.
* Terence Tao, *Analysis II*, Section 6.1.
-/

@[expose] public section

namespace IsLinearMap

/-- The composite of two linear functions between modules over a semiring is linear. -/
theorem comp {R M₁ M₂ M₃ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (T : M₂ → M₃) (S : M₁ → M₂) (hT : IsLinearMap R T) (hS : IsLinearMap R S) :
    IsLinearMap R (fun x => T (S x)) :=
  ((IsLinearMap.mk' T hT).comp (IsLinearMap.mk' S hS)).isLinear

/-- A function between modules over a semiring is linear exactly when it preserves every binary
linear combination. -/
theorem iff_map_linear_combination (R : Type*) {E : Type*} {V : Type*} [Semiring R]
    [AddCommMonoid E] [AddCommMonoid V] [Module R E] [Module R V] (f : E → V) :
    IsLinearMap R f ↔
      ∀ (x y : E) (α β : R),
        f (α • x + β • y) = α • f x + β • f y := by
  constructor
  · intro hf x y α β
    rw [hf.map_add, hf.map_smul, hf.map_smul]
  · intro hf
    refine IsLinearMap.mk ?_ ?_
    · intro x y
      simpa using hf x y (1 : R) (1 : R)
    · intro α x
      simpa using hf x (0 : E) α (0 : R)

end IsLinearMap

/-- Affine equality constraints are preserved by linear combinations whose coefficients sum
to one. -/
theorem affineConstraint_combo_eq {R E V : Type*} [Semiring R]
    [AddCommMonoid E] [AddCommMonoid V] [Module R E] [Module R V]
    (A : E →ₗ[R] V) (b : V)
    {α β : R} (hαβ : α + β = 1)
    {x₁ x₂ : E} {t₁ t₂ : V}
    (hx₁ : A x₁ + b = t₁) (hx₂ : A x₂ + b = t₂) :
    A (α • x₁ + β • x₂) + b = α • t₁ + β • t₂ := by
  -- Rewrite the affine constraint at the convex combination into the weighted endpoint equalities.
  calc
    A (α • x₁ + β • x₂) + b
        = A (α • x₁ + β • x₂) + (α + β) • b := by
            simp [hαβ]
    _ = α • (A x₁ + b) + β • (A x₂ + b) := by
          simp [LinearMap.map_add, smul_add, add_smul, add_assoc, add_left_comm, add_comm]
    _ = α • t₁ + β • t₂ := by rw [hx₁, hx₂]
