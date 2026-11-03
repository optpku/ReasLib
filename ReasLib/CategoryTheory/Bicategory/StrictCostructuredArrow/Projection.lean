/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictCostructuredArrow.Basic

/-!
# Source projection for strict costructured arrows

This module packages the source-object, source-map, and source-cell readouts
as the canonical pseudofunctor to the source bicategory.
-/

@[expose] public section

universe wA vA uA wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace StrictCostructuredArrow

variable [Bicategory.Strict A] [Bicategory.Strict C]
variable {K : StrictPseudofunctor A C} {X : C}

end StrictCostructuredArrow

end Bicategory

end CategoryTheory
