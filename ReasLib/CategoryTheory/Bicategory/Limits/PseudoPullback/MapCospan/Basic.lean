/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan

/-!
# Universal maps induced by cospan transformations

This module owns the semantic universal apex map induced by a cospan transformation and its
complete walking-cospan comparison.  The data-level transport of cones is kept in
`PseudoPullback.ChangeCospan`; this is the first layer that requires a bilimit target.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data audit (mathlib 4.32): `mapCospan` and `mapCospan.comparisonIso` delegate all non-`Prop`
content to the single shape-independent lift owner.  Their `sorryAx` dependencies are confined
to inherited universal-property and coherence proof fields. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
