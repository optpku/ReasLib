/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.DerivedLimit.Limit
public import ReasLib.CategoryTheory.Pro.Sequential.Quotient

/-!
# Inverse-limit maps induced by sequential pro-morphisms

The representative-level inverse-limit construction descends to common-refinement classes of
sequential presentations.  The computation, identity, and composition API below avoids any
choice of a representative and compares to actual pro-morphisms through `quotientToHom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C]
variable {X Y : SequentialInverseSystem C}
variable [HasLimitsOfShape ℕᵒᵖ C]

namespace Quotient

end Quotient

end CategoryTheory.Pro.SequentialHom
