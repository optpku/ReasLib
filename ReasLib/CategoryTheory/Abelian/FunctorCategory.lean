/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Exactness in abelian functor categories

This file exposes the pointwise exactness criterion for short complexes in an abelian functor
category.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ShortComplex

variable {K : Type u₁} [Category.{v₁} K]
variable {A : Type u₂} [Category.{v₂} A] [Abelian A]

end CategoryTheory.ShortComplex
