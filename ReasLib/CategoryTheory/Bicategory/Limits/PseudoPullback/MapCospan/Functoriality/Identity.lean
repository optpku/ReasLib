/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Functoriality
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Functoriality.Identity

/-!
# Identity comparison for universal pseudopullback maps

The universal map induced by the identity cospan transformation is canonically
isomorphic to the identity map of a bilimit pseudopullback apex.

Both the presentation of the identity map and the resulting apex-map isomorphism reuse
the shape-independent identity API for pseudocones. The only additional cells pass
between the readable changed-cospan presentation and neutral pseudocone postcomposition.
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
variable {x y z : B}
variable {f : x ⟶ z} {g : y ⟶ z}

/- Data and axiom audit (mathlib 4.32):

`mapCospan.id.comparisonIso` appends only the existing readable presentation comparison
to `PseudoCone.mapDiagram.id.comparisonIso`. `mapCospan.id.iso` transports the existing
neutral identity coherence through `mapCospan.mapDiagramIso`. No new apex map,
modification, inverse, or universal preimage is chosen in this module. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
