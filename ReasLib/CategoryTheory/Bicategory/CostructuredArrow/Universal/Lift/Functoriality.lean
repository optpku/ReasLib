/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Universal.Lift

/-!
# Functoriality of universal costructured-arrow lifts

Universal lifts are selected through inverse equivalences, so identities and composites agree
with the selected lifts only up to canonical invertible `2`-morphisms. This file owns those
shape-independent comparisons for an arbitrary pseudofunctor `K`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe wA vA uA wC vC uC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow.IsUniversal

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : A ⥤ᵖ C} {X : C}

namespace lift.id.iso

end lift.id.iso

namespace lift.comp.iso

end lift.comp.iso

end Bicategory.ColaxCostructuredArrow.IsUniversal

end CategoryTheory
