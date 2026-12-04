/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category

/-!
# Base change for commutative algebras and module-valued functors

This module re-exports the Mathlib interface for commutative `A`-algebras as
objects of `Under A`. It includes `CommRingCat.tensorProd`, which sends an
`A`-algebra `B` to `S ⊗[A] B` over `S`, and its identification with pushout
along `A → S`.

It also re-exports `ModuleValuedFunctor`. Such a functor assigns a `B`-module
to each `A`-algebra `B` and a semilinear transition map to each algebra map.
Morphisms of these functors are families of linear maps that commute with the
transition maps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor

end ModuleValuedFunctor
