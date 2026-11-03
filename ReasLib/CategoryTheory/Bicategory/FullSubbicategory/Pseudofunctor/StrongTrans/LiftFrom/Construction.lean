/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations from an existing full-subbicategory pseudofunctor

This construction lifts only the ambient target of a strong transformation. The source remains
the supplied pseudofunctor into the full subbicategory, preserving its canonical owner and exact
endpoint.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

universe w v u wA vA uA

namespace ObjectProperty.FullSubbicategory.StrongTrans

variable {D : Type u} [Bicategory.{w, v} D]
variable {P : ObjectProperty D}
variable {A : Type uA} [Bicategory.{wA, vA} A]

namespace Implementation.LiftFrom

variable (G : Pseudofunctor A P.FullSubbicategory) (H : Pseudofunctor A D)
variable (hH : ∀ X : A, P (H.obj X))
variable (η : Pseudofunctor.StrongTrans
  (G.comp (FullSubbicategory.ι P).toPseudofunctor) H)

end Implementation.LiftFrom

end ObjectProperty.FullSubbicategory.StrongTrans

end CategoryTheory
