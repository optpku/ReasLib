/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Functoriality
public import ReasLib.CategoryTheory.Pro.Sequential.Realization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shift and natural-transformation representatives of sequential pro-morphisms

@stack 0G2W

This leaf supplies canonical monotone representatives associated to maps of sequential inverse
systems.  The public API uses `Pro.SequentialHom` directly; it does not retain the former
chapter-local representative spelling.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v uB vB

namespace CategoryTheory

namespace Pro.SequentialHom

variable {A : Type u} [Category.{v} A] {X Y : SequentialInverseSystem A}

/-- Build a sequential pro-morphism representative from a natural transformation out of the
source inverse system shifted by `c`. -/
def ofShiftNatTrans (c : ℕ) (α : X.shift c ⟶ Y) :
    Pro.SequentialHom X Y where
  reindex :=
    { toFun := fun n ↦ c + n
      monotone' := fun _ _ h ↦ Nat.add_le_add_left h c }
  hom := α

/-- The sequential representative induced by a natural transformation of inverse systems. -/
def ofNatTrans (α : X ⟶ Y) : Pro.SequentialHom X Y where
  reindex := OrderHom.id
  hom := α

/-- Convert a natural transformation indexed by `OrderDual ℕ` into the canonical sequential
inverse-system presentation. -/
def ofOrderDualNatTrans {X Y : OrderDual ℕ ⥤ A} (α : X ⟶ Y) :
    Pro.SequentialHom
      ((orderDualEquivalence ℕ).inverse ⋙ X)
      ((orderDualEquivalence ℕ).inverse ⋙ Y) :=
  ofNatTrans (Functor.whiskerLeft (orderDualEquivalence ℕ).inverse α)

end Pro.SequentialHom

end CategoryTheory
