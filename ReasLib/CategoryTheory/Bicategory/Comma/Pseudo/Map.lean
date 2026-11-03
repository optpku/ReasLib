/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Map
public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Identity
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor

/-!
# Mapping pseudo comma bicategories

This leaf restricts colax comma mapping along a pseudofunctor to the
invertible-comparison pseudo comma bicategories.
-/

@[expose] public section

universe wA vA uA wB vB uB wC vC uC wD vD uD

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

namespace PseudoComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end PseudoComma

end Bicategory

end CategoryTheory
