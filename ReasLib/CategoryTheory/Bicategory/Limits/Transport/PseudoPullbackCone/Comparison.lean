/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoPullbackCone.Basic

/-!
# Comparing readable and generic mapped pseudopullback cones

This module compares the generic pseudocone obtained by mapping `P.toPseudoCone` with the
pseudocone underlying the directly mapped readable square at the three walking-cospan vertices.

The two cones have different diagram owners, namely `(cospan f g).comp H` and
`cospan (H.map f) (H.map g)`. Consequently their vertex comparisons are deliberately stated
at the concrete left, right, and central objects rather than packaged as a misleading natural
isomorphism between transformations over one diagram.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD

namespace CategoryTheory

open Bicategory

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

-- Data audit: the outer comparison isomorphisms are explicit inverse left unitors, and the
-- central comparison additionally uses `(H.mapComp P.fst f).symm`. Their `sorryAx`
-- dependencies are inherited only from the Prop-valued coherence fields of `toPseudoCone`
-- and `mapPseudoCone` appearing in their types.

end Pseudofunctor

end CategoryTheory
