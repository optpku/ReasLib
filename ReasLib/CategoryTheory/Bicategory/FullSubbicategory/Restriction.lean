/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting category equivalences to full subbicategories

A strict bicategory has an underlying ordinary category.  This file supplies the ordinary
category interface of an object-property full subbicategory and uses it to restrict an ambient
category equivalence.  The construction keeps the ambient functors and their unit and counit as
explicit data; only property transport and functoriality laws are proof-valued.
-/

@[expose] public section

universe w v vA u uA

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace ObjectProperty.FullSubbicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
variable {P : ObjectProperty D} {X Y Z : P.FullSubbicategory}

/-- Lift an ambient morphism to the underlying ordinary category of a full subbicategory. -/
abbrev homMk (f : X.1 ⟶ Y.1) : X ⟶ Y :=
  Bicategory.InducedBicategory.mkHom f

/-- The ordinary forgetful functor from a full subbicategory to its ambient strict bicategory. -/
abbrev forgetFunctor (P : ObjectProperty D) : P.FullSubbicategory ⥤ D :=
  (ObjectProperty.FullSubbicategory.ι P).toFunctor

namespace toFullSubcategory

/-- The ordinary full-subcategory object underlying a full-subbicategory object. -/
def obj (X : P.FullSubbicategory) : P.FullSubcategory :=
  ⟨X.1, X.2⟩

/-- Forget a full-subbicategory morphism to the ordinary full subcategory. -/
def map {X Y : P.FullSubbicategory} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  ObjectProperty.homMk f.hom

end toFullSubcategory

namespace fromFullSubcategory

/-- The full-subbicategory object corresponding to an ordinary full-subcategory object. -/
def obj (X : P.FullSubcategory) : P.FullSubbicategory :=
  ⟨X.obj, X.property⟩

/-- Lift an ordinary full-subcategory morphism to the full subbicategory. -/
def map {X Y : P.FullSubcategory} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  homMk f.hom

end fromFullSubcategory

namespace categoryEquivalence

end categoryEquivalence

end ObjectProperty.FullSubbicategory

namespace Equivalence

variable {A : Type uA} [Category.{vA} A]
variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

namespace restrictFullSubbicategory

end restrictFullSubbicategory

end Equivalence

end CategoryTheory
