/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Galois.Equivalence

/-!
# The equivalence with finite continuous actions

For a Galois category equipped with a fiber functor `F`, this module records the
equivalence given by `functorToContAction F`. It identifies the Galois category
with finite sets carrying a continuous action of `Aut F`.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.PreGaloisCategory

/-- The functor induced by a fiber functor on a Galois category is an equivalence
with the category of finite continuous actions of its automorphism group. -/
theorem functorToContAction_isEquivalence {C : Type u} [Category.{v} C]
    (F : C ⥤ FintypeCat.{w}) [GaloisCategory C] [FiberFunctor F] :
    (functorToContAction F).IsEquivalence := inferInstance

end CategoryTheory.PreGaloisCategory
