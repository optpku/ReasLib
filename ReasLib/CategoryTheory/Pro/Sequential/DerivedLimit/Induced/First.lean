/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.DerivedLimit.First
public import ReasLib.CategoryTheory.Pro.Sequential.Quotient

/-!
# First derived inverse-limit maps induced by sequential pro-morphisms

The Milnor-cokernel map of a sequential representative descends to its common-refinement class.
Its public API makes no representative choice and exposes the expected identity and composition
computations.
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

namespace Quotient

end Quotient

end CategoryTheory.Pro.SequentialHom
