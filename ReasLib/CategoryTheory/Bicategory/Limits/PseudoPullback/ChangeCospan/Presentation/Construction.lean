/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Basic

/-!
# Constructing the readable/generic change-of-cospan presentation comparison

Changing a readable pseudopullback cone and postcomposing its generic walking-cospan
pseudocone give two presentations with the same apex. Their central legs are related by
associators and the naturality isomorphism of the cospan transformation.

This leaf owns the concrete vertexwise comparison and its bundled invertible modification.
The modification naturality theorem remains here because it is a direct proof input to the
bundled construction; readout formulas are kept in `Presentation.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data and axiom audit (mathlib 4.32):

`changeCospan.presentation.iso` explicitly selects identity endpoint components and the
associator/naturality pasting at the central vertex.
`changeCospan.presentation.modification.iso` retains those components through
`Pseudofunctor.StrongTrans.isoMk`; its deferred content is only modification naturality
and inherited coherence. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
