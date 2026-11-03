/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations into locally induced bicategories

This file lifts strong transformations whose components satisfy a selected hom
property.  The generic construction works over an arbitrary source bicategory and
arbitrary pseudofunctors.  Specializations at the canonical inclusion provide
transformations to and from the identity pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.LocallyInducedBicategory

open CategoryTheory ObjectProperty
open scoped CategoryTheory.Bicategory

universe w v u uB wA vA uA

variable {B : Type uB}
variable {D : Type u} [Bicategory.{w, v} D]
variable {F : B → D} {Q : HomProperty F} [Q.IsMultiplicative]

namespace StrongTrans

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {A : Type uA} [Bicategory.{wA, vA} A]

namespace Implementation.Lift
variable (G H : Pseudofunctor A (InducedBicategory D F))
variable (map_mem_G : ∀ {X Y : A} (f : X ⟶ Y),
  Q (G.obj X) (G.obj Y) (G.map f).hom)
variable (map_mem_H : ∀ {X Y : A} (f : X ⟶ Y),
  Q (H.obj X) (H.obj Y) (H.map f).hom)
variable (η : Pseudofunctor.StrongTrans G H)
variable (app_mem : ∀ X : A,
  Q (G.obj X) (H.obj X) (η.app X).hom)

end Implementation.Lift

namespace Implementation.ToId

end Implementation.ToId

namespace Implementation.FromId

end Implementation.FromId

end StrongTrans

end CategoryTheory.Bicategory.LocallyInducedBicategory
