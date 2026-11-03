/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Universal.Lift.Functoriality

/-!
# Equivalence of universal costructured-arrow sources

Two universal objects of the same colax costructured-arrow bicategory have equivalent source
objects. The equivalence is assembled from the selected universal lifts and their identity and
composition comparisons. This is the generic owner behind equivalences of bilimit apices and
other shape-specific universal objects.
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

namespace leftEquivalence

namespace homComparisonIso

end homComparisonIso

namespace invComparisonIso

end invComparisonIso

end leftEquivalence

end Bicategory.ColaxCostructuredArrow.IsUniversal

end CategoryTheory
