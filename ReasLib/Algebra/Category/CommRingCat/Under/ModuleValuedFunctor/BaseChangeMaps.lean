/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.BaseChange
public import Mathlib.Algebra.Category.Ring.Under.Basic

/-!
# Maps of algebras for base change

This module re-exports change-of-rings tools and the description of commutative
`A`-algebras as objects of `Under A`. In this category the tensor product
construction for extension of the algebra base is naturally isomorphic to
pushout along the base-ring map.
-/

@[expose] public section

open CategoryTheory

universe u

variable {A A' : CommRingCat.{u}}

namespace ModuleValuedFunctor

end ModuleValuedFunctor

namespace CategoryTheory.Under

end CategoryTheory.Under
