/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Hyperplanes as level sets

For a real linear functional, `LinearMap.levelSet` consists of the points where the
functional takes a prescribed value. The predicate `is_hyperplane` characterizes
sets that arise this way from a nonzero functional.
-/

@[expose] public section

universe u

variable {H : Type u} [AddCommMonoid H] [Module ℝ H]

/-- The level set of a real linear functional `f` at the scalar `η`. -/
def LinearMap.levelSet (f : H →ₗ[ℝ] ℝ) (η : ℝ) : Set H :=
  {x | f x = η}

/-- A set is a hyperplane if it is a level set of a nonzero real linear functional. -/
def is_hyperplane (s : Set H) : Prop :=
  ∃ f : H →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ η : ℝ, s = f.levelSet η

/-- Membership in the level set of `f` at `η` is the equation `f x = η`. -/
theorem LinearMap.mem_levelSet_iff {f : H →ₗ[ℝ] ℝ} {η : ℝ} {x : H} :
    x ∈ f.levelSet η ↔ f x = η :=
  Iff.rfl

/-- The level set of a nonzero real linear functional is a hyperplane. -/
theorem is_hyperplane_setOf_eq (f : H →ₗ[ℝ] ℝ) (hf : f ≠ 0) (η : ℝ) :
    is_hyperplane {x | f x = η} :=
  ⟨f, hf, η, rfl⟩
