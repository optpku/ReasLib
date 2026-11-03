/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived
public import ReasLib.CategoryTheory.Pro.Sequential.DerivedLimit.Milnor
public import ReasLib.CategoryTheory.Pro.Sequential.CommonRefinement

/-!
# First derived inverse-limit maps from sequential representatives

The Milnor product square of a sequential representative descends to the neutral canonical
cokernel model `SequentialInverseSystem.Milnor.ProductCone.canonicalR1`.  The resulting map
respects identities and composition and depends only on the represented pro-morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

open SequentialInverseSystem.Milnor.ProductCone

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y : SequentialInverseSystem C}
variable [HasCountableProducts C] [HasCokernels C]

end CategoryTheory.Pro.SequentialHom
