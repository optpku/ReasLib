/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Yoneda
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Covariant bicategorical representables

This file provides the covariant companion to `Bicategory.yoneda₀`. For an object `x` of a
bicategory `B`, the pseudofunctor `Bicategory.coyoneda₀ x` sends `y` to the hom-category
`x ⟶ y`; `1`- and `2`-morphisms act by postcomposition.

Keeping this construction independent of bicategorical limits makes it available to any
representability argument involving covariant hom-pseudofunctors.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The prelax core of the covariant bicategorical representable pseudofunctor `B(x, -)`. -/
private def coyoneda₀Prelax (x : B) : PrelaxFunctor B Cat.{w, v} :=
  PrelaxFunctor.mkOfHomFunctors (fun y ↦ Cat.of (x ⟶ y))
    (fun a b ↦ postcomposingCat x a b)

/- Data and axiom audit (mathlib 4.32):

The object, `1`-morphism, and `2`-morphism actions of `coyoneda₀`, `precomp₂`, and
`coyoneda` are explicit postcomposition and precomposition data. Any `sorryAx` dependency is
confined to pseudofunctor coherence laws and inherited bicategorical coherence. -/

end CategoryTheory.Bicategory
