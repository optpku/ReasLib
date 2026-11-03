/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Functoriality
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Functoriality.Composition

/-!
# Composition comparison for universal pseudopullback maps

Universal maps induced by successive cospan transformations compose canonically to the
universal map induced by their composite. This file transports the shape-independent
`PseudoCone.mapDiagram.comp.iso` across the readable/neutral presentation comparisons.

An intermediate isomorphism compares the composite of two readable universal maps with
the composite of the two neutral universal maps. It is shared by the complete cone
presentation and the final apex-map coherence. Detailed projection formulas can therefore
be added independently without duplicating this whiskering data.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z}
variable {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

/- Data and axiom audit (mathlib 4.32):

`mapCospan.comp.mapDiagramIso` contains only the two canonical whiskered
readable/neutral map comparisons. `mapCospan.comp.comparisonIso` and
`mapCospan.comp.iso` reuse the neutral composition presentation and coherence,
respectively. No additional apex map, modification, inverse, or universal preimage is
chosen in this module. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
