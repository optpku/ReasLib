/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations to an existing full-subbicategory pseudofunctor

This construction lifts only the ambient source of a strong transformation. The target remains
the supplied pseudofunctor into the full subbicategory, so canonical target owners such as cospan
projections are retained without endpoint wrappers or equality transport.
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

namespace Implementation.LiftTo

variable (G : Pseudofunctor A D) (H : Pseudofunctor A P.FullSubbicategory)
variable (hG : ∀ X : A, P (G.obj X))
variable (η : Pseudofunctor.StrongTrans G
  (H.comp (FullSubbicategory.ι P).toPseudofunctor))

end Implementation.LiftTo

end ObjectProperty.FullSubbicategory.StrongTrans

end CategoryTheory
