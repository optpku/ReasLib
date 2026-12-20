/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Semigroupal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Commutativity constraints on semigroupal categories

A commutativity constraint on a semigroupal category consists of natural
isomorphisms interchanging the two tensor factors. Swapping the factors twice
gives the identity. The predicate `CommutativityConstraint.IsCompatible`
expresses compatibility with the associator by requiring the inverse-associator
hexagon to commute.
-/

@[expose] public section

namespace CategoryTheory.SemigroupalCategory

universe u v

/-- A chosen natural involutive commutativity constraint on a unit-free tensor category.
Compatibility with the associator is a separate property. -/
structure CommutativityConstraint (C : Type u) [Category.{v} C]
    [SemigroupalCategory C] where
  /-- The component isomorphisms interchanging the two tensor factors. -/
  braiding : ∀ X Y : C, tensorObj X Y ≅ tensorObj Y X
  /-- Naturality in both tensor factors. -/
  naturality : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    tensorHom f g ≫ (braiding Y₁ Y₂).hom = (braiding X₁ X₂).hom ≫ tensorHom g f
  /-- Interchanging the factors twice is the identity. -/
  symmetry : ∀ X Y : C,
    (braiding X Y).hom ≫ (braiding Y X).hom = 𝟙 (tensorObj X Y)

namespace CommutativityConstraint

section Semigroupal

variable {C : Type u} [Category.{v} C] [SemigroupalCategory C]

/-- A commutativity constraint is compatible with the associator when the
inverse-associator hexagon commutes for every triple of objects. -/
def IsCompatible (ψ : CommutativityConstraint C) : Prop :=
  ∀ X Y Z : C,
    (associator X Y Z).inv ≫ (ψ.braiding (tensorObj X Y) Z).hom ≫
        (associator Z X Y).inv =
      whiskerLeft X (ψ.braiding Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (ψ.braiding X Z).hom Y

end Semigroupal

section Symmetric

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

end Symmetric

end CommutativityConstraint

end CategoryTheory.SemigroupalCategory
