/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Endomorphisms and functor categories

This module re-exports Mathlib's endomorphism monoids and automorphism groups,
arrow categories with commutative squares as morphisms, and functor categories
with natural transformations as morphisms. It also re-exports the category of
types and functions and pointwise algebraic structures on dependent function types.
-/

@[expose] public section

universe u v w z

namespace CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] (F : C ⥤ D)

end Functor

end CategoryTheory
