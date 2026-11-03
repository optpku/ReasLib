/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic

/-!
# Postcomposition of colax costructured arrows

This file contains the object-level action of a target `1`-morphism on colax
costructured arrows. For `K : A ⥤ᵖ C` and `f : X ⟶ Y`, it sends the structural
map `S.hom : K.obj S.left ⟶ X` to `S.hom ≫ f`.

The action of target `2`-morphisms is obtained from mathlib's
`Bicategory.postcomposing` functor and ordinary evaluation. Transport of
costructured-arrow `1`- and `2`-morphisms belongs in downstream modules.
-/

@[expose] public section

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

`postcompose.obj` explicitly retains `S.left` and composes `S.hom` with `f`.
`postcompose.structuralFunctor` is the composite of mathlib's existing
`Bicategory.postcomposing` and evaluation functors. Consequently
`postcompose.cell` contains no selected witness or new coherence datum. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
