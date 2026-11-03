/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.CategoryTheory.Bicategory.Zigzag
public import ReasLib.CategoryTheory.ConnectedComponents
import Mathlib.Tactic.CrossRefAttribute

/-!
# The homotopy category of a bicategory

The homotopy `1`-category keeps the objects of a bicategory and takes connected components of
each hom-category. This file contains only the category and its representative API.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open scoped Bicategory

namespace Bicategory

namespace HomotopyCategory

/-- An object of the homotopy category records an object of the bicategory. -/
structure Obj (B : Type u) where
  /-- The underlying object of the bicategory. -/
  as : B

variable {B : Type u} [Bicategory.{w, v} B]

/-- Morphisms of the homotopy category are connected components of hom-categories. -/
def Hom (X Y : Obj B) : Type v := ConnectedComponents (X.as ⟶ Y.as)

/-- The identity component is represented by the identity `1`-morphism. -/
def id (X : Obj B) : Hom X X := ConnectedComponents.mk (𝟙 X.as)

section CategoryImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end CategoryImplementation

end HomotopyCategory

namespace HomotopyCategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace mkHom

end mkHom

end HomotopyCategory

end Bicategory

end CategoryTheory
