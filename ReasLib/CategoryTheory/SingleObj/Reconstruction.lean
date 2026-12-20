/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Basic.lean
-/

module

public import Mathlib.CategoryTheory.SingleObj
import ReasLib.Tactic.StacksAttribute

/-!
# Reconstruction of one-object categories

This module identifies any category with a subsingleton object type with the one-object category
of the endomorphism monoid of a chosen object.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory

namespace SingleObj.Reconstruction

/-- A morphism in a category with subsingleton object type, transported to an endomorphism of
the chosen object `c`. -/
def toMap
    {C : Type u} [Category.{v} C] [Subsingleton C] (c : C)
    {X Y : C} (f : X ⟶ Y) : End c :=
  End.of (eqToHom (Subsingleton.elim c X) ≫ f ≫ eqToHom (Subsingleton.elim Y c))

end SingleObj.Reconstruction

end CategoryTheory

@[stacks 0019 "with `f` the identity it follows that every one-object category is equivalent
to its endomorphism monoid, which for groupoids is a group by `CategoryTheory.End.group`"]
instance CategoryTheory.SingleObj.isEquivalence_functor {C : Type*} [Category* C]
    [Subsingleton C] {X : C} {M : Type*} [Monoid M] (f : M ≃* End X) :
    (functor f.toMonoidHom).IsEquivalence where
  full := ⟨End.homEquiv.surjective.comp f.surjective⟩
  faithful := ⟨fun h ↦ f.injective (End.homEquiv.injective h)⟩
  essSurj := ⟨fun _ ↦ ⟨star M, ⟨eqToIso <| Subsingleton.elim _ _⟩⟩⟩
