/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Widesubcategory
public import ReasLib.RingTheory.RingHom.Local.Map

/-!
# Local algebra object and morphism properties

This module defines the object property of local algebras and the morphism property of local
algebra homomorphisms.
-/

@[expose] public section

open CategoryTheory

universe u v

variable (A : Type u) [CommRing A]

/-- The property that an `A`-algebra is local and that its structure map is local. -/
def LocalAlgCat.objectProperty : ObjectProperty (CommAlgCat.{v} A) :=
  fun T ↦ IsLocalRing T ∧ IsLocalHom (algebraMap A T)

/-- The property that a morphism between local `A`-algebras is a local ring homomorphism. -/
def LocalAlgCat.morphismProperty :
    MorphismProperty (LocalAlgCat.objectProperty.{u, v} A).FullSubcategory :=
  fun _ _ f ↦ IsLocalHom f.hom.hom.toRingHom

