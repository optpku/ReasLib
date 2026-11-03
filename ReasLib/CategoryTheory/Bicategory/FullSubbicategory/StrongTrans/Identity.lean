/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrongTrans.Lift

/-!
# Full-subbicategory strong transformations to and from identity

This leaf restricts ambient strong transformations between a strict endopseudofunctor and the
identity to the full subbicategory preserved by that endopseudofunctor.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ObjectProperty.FullSubbicategory

open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

variable {D : Type u} [Bicategory.{w, v} D]
variable {P : ObjectProperty D}

namespace StrongTrans

namespace ToId

variable (F : StrictPseudofunctor D D) (hF : ∀ X : D, P X → P (F.obj X))
variable (η : Pseudofunctor.StrongTrans F.toPseudofunctor (Pseudofunctor.id D))

end ToId

namespace FromId

variable (F : StrictPseudofunctor D D) (hF : ∀ X : D, P X → P (F.obj X))
variable (η : Pseudofunctor.StrongTrans (Pseudofunctor.id D) F.toPseudofunctor)

end FromId

end StrongTrans

end CategoryTheory.ObjectProperty.FullSubbicategory
