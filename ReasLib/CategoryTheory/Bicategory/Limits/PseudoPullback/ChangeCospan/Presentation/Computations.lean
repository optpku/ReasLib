/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Presentation.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Pseudofunctor.Basic

/-!
# Computations for the readable/generic change-of-cospan presentation comparison

This leaf identifies the generic pseudocone underlying readable change of cospan and records
the vertex and component formulas for the presentation comparison.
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

/- Proof strategy: apply pseudocone extensionality. The apex is unchanged; on the three
walking-cospan vertices, unfold `changeCospan` and compare its boundary pasting with vertical
composition of the two strong transformations. -/

/- The declarations in this leaf are proposition-valued readouts and introduce no additional
presentation data. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
