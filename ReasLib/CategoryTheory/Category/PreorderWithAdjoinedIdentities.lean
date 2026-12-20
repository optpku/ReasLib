/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Preorder transitions with adjoined identities

Original preorder transitions, including reflexive transitions, are retained as
arrows distinct from the adjoined categorical identities.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

/-- The objects of a preorder, with categorical identities adjoined to its transitions. -/
def PreorderWithAdjoinedIdentities (I : Type u) : Type u := I

namespace PreorderWithAdjoinedIdentities

variable {I : Type u} [Preorder I]

/-- Morphisms are equality arrows together with the original preorder transitions. -/
def Hom (first second : PreorderWithAdjoinedIdentities I) : Type :=
  PLift (first = second) ⊕ PLift (LE.le (α := I) first second)

/-- The adjoined categorical identity at a preorder object. -/
def id (index : PreorderWithAdjoinedIdentities I) : Hom index index :=
  Sum.inl ⟨rfl⟩

/-- Composition transports along equalities and composes preorder transitions transitively. -/
def comp {first second third : PreorderWithAdjoinedIdentities I}
    (firstArrow : Hom first second) (secondArrow : Hom second third) : Hom first third :=
  match firstArrow, secondArrow with
  | Sum.inl ⟨rfl⟩, arrow => arrow
  | Sum.inr inequality, Sum.inl ⟨rfl⟩ => Sum.inr inequality
  | Sum.inr firstLe, Sum.inr secondLe => Sum.inr ⟨le_trans firstLe.down secondLe.down⟩

variable {C : Type v} [Category.{w} C]

/-- The map assigned by the lifted functor to an equality or preorder arrow. -/
def liftMap (objects : I → C)
    (maps : ∀ {first second : I}, first ≤ second → (objects first ⟶ objects second))
    (maps_comp : ∀ {first second third : I} (firstLe : first ≤ second)
      (secondLe : second ≤ third),
      maps (le_trans firstLe secondLe) = maps firstLe ≫ maps secondLe)
    {first second : PreorderWithAdjoinedIdentities I} (arrow : Hom first second) :
    objects first ⟶ objects second :=
  match arrow with
  | Sum.inl equality => eqToHom (congrArg objects equality.down)
  | Sum.inr inequality => maps inequality.down

end PreorderWithAdjoinedIdentities

end CategoryTheory
