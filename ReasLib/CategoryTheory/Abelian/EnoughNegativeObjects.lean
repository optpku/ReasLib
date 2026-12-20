/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Enough negative objects

An abelian category has enough negative objects when every object `M`
admits an epimorphism from an object `N` such that every morphism from
`M` to `N` is zero. This condition is formalized as
`CategoryTheory.HasEnoughNegativeObjects`.

## References

* The Stacks Project, Chapter 57.
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-- An abelian category has enough negative objects when every object `M` admits
an epimorphism `N ⟶ M` from an object receiving only zero maps from `M`. -/
def HasEnoughNegativeObjects (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ M : C, ∃ (N : C) (t : N ⟶ M), Epi t ∧ ∀ g : M ⟶ N, g = 0

end CategoryTheory
