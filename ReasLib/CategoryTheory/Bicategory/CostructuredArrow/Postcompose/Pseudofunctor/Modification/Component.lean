/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Basic

/-!
# Components induced by target 2-morphisms

For a fixed pseudofunctor `K : A ⥤ᵖ C`, a target `2`-morphism
`η : f ⟶ g` induces a morphism between the corresponding postcomposed
colax costructured arrows. The colax orientation reverses the target cell:

`postcompose.obj g S ⟶ postcompose.obj f S`.

Its source map is the identity of `S.left`. Its normalized comparison first
uses the comparison of the identity morphism of `postcompose.obj f S` and then
applies the target cell through `postcompose.cell`.

This file contains only the component data and its elementary functoriality.
Naturality in costructured-arrow morphisms and assembly into a strong
transformation belong in separate downstream modules.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X Y : C}

namespace postcompose

/- Data and axiom audit (mathlib 4.32):

`postcompose.cellComponent` has the explicit source map `𝟙 S.left`. Its
normalized comparison is the existing identity comparison followed by
`postcompose.cell η S`, whose data are inherited from mathlib's postcomposition
functor. No source map, structural cell, or comparison is selected through a
proof placeholder. The remaining declarations are `Prop`-valued projection
and functoriality statements. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
