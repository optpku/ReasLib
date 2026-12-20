/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Artinian and Noetherian modules

For a commutative ring `R`, `ArtinianModuleCat R` and `NoetherianModuleCat R` are full
subcategories of `ModuleCat R`. Their objects satisfy the descending and ascending chain
conditions on submodules, respectively, and their morphisms are the usual `R`-linear maps.
Objects in either subcategory coerce to their underlying carrier types.
-/

@[expose] public section

universe u

open CategoryTheory

namespace ModuleCat

variable (R : Type u) [CommRing R]

end ModuleCat

/-- The full category of `R`-modules satisfying the descending chain condition. -/
abbrev ArtinianModuleCat (R : Type u) [CommRing R] :=
  (isArtinianObject : ObjectProperty (ModuleCat.{u} R)).FullSubcategory

/-- The full category of `R`-modules satisfying the ascending chain condition. -/
abbrev NoetherianModuleCat (R : Type u) [CommRing R] :=
  (isNoetherianObject : ObjectProperty (ModuleCat.{u} R)).FullSubcategory

/-- The carrier type of an Artinian module object. -/
@[reducible]
def ArtinianModuleCat.carrier {R : Type u} [CommRing R]
    (M : ArtinianModuleCat R) : Type u := M.obj.carrier

/-- An Artinian module object coerces to its carrier type. -/
instance ArtinianModuleCat.instCoeSort {R : Type u} [CommRing R] :
    CoeSort (ArtinianModuleCat R) (Type u) := ⟨ArtinianModuleCat.carrier⟩

attribute [coe] ArtinianModuleCat.carrier

/-- The carrier type of a Noetherian module object. -/
@[reducible]
def NoetherianModuleCat.carrier {R : Type u} [CommRing R]
    (M : NoetherianModuleCat R) : Type u := M.obj.carrier

/-- A Noetherian module object coerces to its carrier type. -/
instance NoetherianModuleCat.instCoeSort {R : Type u} [CommRing R] :
    CoeSort (NoetherianModuleCat R) (Type u) := ⟨NoetherianModuleCat.carrier⟩

attribute [coe] NoetherianModuleCat.carrier

namespace ArtinianModuleCat

end ArtinianModuleCat

namespace NoetherianModuleCat

end NoetherianModuleCat
