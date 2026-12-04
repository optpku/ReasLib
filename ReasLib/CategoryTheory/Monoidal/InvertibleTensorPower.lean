/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower

/-!
# Invertible objects and tensor powers

This module re-exports the theory of invertible objects and the construction of tensor powers in
a monoidal category. The imports characterize invertibility by tensoring equivalences and by the
existence of a two-sided tensor inverse, and provide functorial iterated tensor products with a
choice of degree-zero object.
-/

@[expose] public section

universe u v

namespace CategoryTheory.MonoidalCategory.isInvertibleObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end CategoryTheory.MonoidalCategory.isInvertibleObject
