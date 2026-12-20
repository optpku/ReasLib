/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedProduct.HomFamily
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Universe-lifted coyoneda-indexed products

This leaf is the cross-universe product-side companion of
`Functor.indexedCoprod.uliftYoneda`. It keeps the index universe independent from the category of
values while exposing the same compatible-family, evaluation, variance, and representability API
as the plain `indexedProd.coyoneda` owner.

The opposite-oriented product owner remains in `IndexedProduct.Op`; this file deliberately owns
only the ordinary presheaf orientation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w i d v u

namespace CategoryTheory.Functor

variable {E : Type i} [Category.{d} E]
variable {C : Type u} [Category.{v} C]

namespace indexedProd.uliftCoyoneda

variable (e : E)

namespace HomFamily

/-- Evaluate a compatible family indexed by `uliftCoyoneda.obj (op e)` at the lifted identity. -/
@[stacks 017M "lifted coyoneda identity evaluation"]
def eval {X : C} {V : Eᵒᵖ ⥤ C}
    (F : indexedProd.HomFamily.Compatible
      (CategoryTheory.uliftCoyoneda.{w}.obj (op e)) V ((Functor.const Eᵒᵖ).obj X)) :
    V.obj (op e) ⟶ X :=
  F.1 (op e) (ULift.up (𝟙 e))

/-- A map at the representing object induces a lifted coyoneda-indexed family. -/
@[stacks 017M "family induced by a lifted coyoneda map"]
def ofMap (V : Eᵒᵖ ⥤ C) {X : C} (f : V.obj (op e) ⟶ X) :
    indexedProd.HomFamily
      (CategoryTheory.uliftCoyoneda.{w}.obj (op e)) V ((Functor.const Eᵒᵖ).obj X) :=
  fun Delta g ↦ V.map (Opposite.op g.down) ≫ f

end HomFamily

end indexedProd.uliftCoyoneda

end CategoryTheory.Functor
