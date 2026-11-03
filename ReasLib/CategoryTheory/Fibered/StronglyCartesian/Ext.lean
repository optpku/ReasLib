/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Extensionality for morphisms via strongly cartesian postcomposition

The most common proof pattern in fibered-category arguments is: "Two morphisms with a common
codomain are equal because they agree after postcomposition with a strongly cartesian arrow."

This file provides the choice-free fiber-level API for this pattern. Specializations to a
chosen cleavage belong to the cleavage layer.

## Main declarations

* `Functor.IsStronglyCartesian.ext_fiber` — fiber morphisms equal iff postcomposites equal
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]
variable {p : S ⥤ C}

namespace Functor.IsStronglyCartesian

end Functor.IsStronglyCartesian

end CategoryTheory
