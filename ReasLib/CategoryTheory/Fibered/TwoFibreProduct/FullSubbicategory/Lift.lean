/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Lift
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-! # Literal lifts into full-subbicategory two-fibre products

The square's two functors and invertible comparison supply all lift data.
Closure of the object property is needed only for the chosen apex membership.
-/

@[expose] public section

open CategoryTheory Bicategory ObjectProperty
open scoped Bicategory BasedFunctor

noncomputable section

universe u v w vB

namespace CategoryTheory.TwoFibreProduct

variable {C : Type u} [Category.{v} C]
variable {P : ObjectProperty
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

variable {X Y S : P.FullSubbicategory} {F : X ⟶ S} {G : Y ⟶ S}

end CategoryTheory.TwoFibreProduct
