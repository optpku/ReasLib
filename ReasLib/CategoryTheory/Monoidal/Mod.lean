/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Module objects over monoid objects

This module re-exports Mathlib's theory of module objects for a monoidal category
acting on another category. It includes unital and associative actions of monoid
objects, action-preserving morphisms, and the resulting categories of modules,
along with the additive versions of these constructions.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end CategoryTheory.ModObj
