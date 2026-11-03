/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

@[expose] public section

/-!
# Uniform Homological Dimension

Uniform projective- and injective-dimension bounds are equivalent in an abelian category: both
say that the same higher extension groups vanish, with the source or target allowed to vary.
-/

universe v u

namespace CategoryTheory.HomologicalDimension

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.HomologicalDimension
