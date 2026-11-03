/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Strong transformations between strict full-subbicategory lifts

This leaf lifts strong transformations between ambient strict pseudofunctors and provides the
specializations whose other endpoint is the canonical full-subbicategory inclusion.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ObjectProperty.FullSubbicategory

open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

variable {D : Type u} [Bicategory.{w, v} D]
variable {P : ObjectProperty D}

namespace StrongTrans

section Lift

universe wA vA uA

variable {A : Type uA} [Bicategory.{wA, vA} A]

namespace Lift

variable (F G : StrictPseudofunctor A D)
variable (hF : ∀ X : A, P (F.obj X)) (hG : ∀ X : A, P (G.obj X))
variable (η : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor)

end Lift

end Lift

end StrongTrans

end CategoryTheory.ObjectProperty.FullSubbicategory
