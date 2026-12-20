/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Lattice
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Submodular functions on lattices

Submodularity is expressed by the meet-join inequality for functions from a
lattice to an additive preordered type, with finite-set specializations.
-/

@[expose] public section

variable {β α : Type*} [Lattice β] [Preorder α] [Add α]

/-- A function is submodular when its meet and join values sum to at most the
sum of its values at each pair of points. -/
def Submodular (f : β → α) : Prop :=
  ∀ x y : β, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- The submodularity inequality written with the values at the original
points on the left-hand side. -/
theorem submodular_iff_ge (f : β → α) :
    Submodular f ↔
      ∀ x y : β, f x + f y ≥ f (x ⊓ y) + f (x ⊔ y) :=
  Iff.rfl

variable {ι : Type*} [DecidableEq ι]

/-- For finite subsets, submodularity is the intersection-union inequality. -/
theorem submodular_finset_iff (f : Finset ι → α) :
    Submodular f ↔
      ∀ S T : Finset ι, f (S ∩ T) + f (S ∪ T) ≤ f S + f T :=
  Iff.rfl

/-- The finite-subset submodularity inequality in the greater-than-or-equal
orientation. -/
theorem submodular_finset_iff_ge (f : Finset ι → α) :
    Submodular f ↔
      ∀ S T : Finset ι, f S + f T ≥ f (S ∩ T) + f (S ∪ T) :=
  Iff.rfl

end
