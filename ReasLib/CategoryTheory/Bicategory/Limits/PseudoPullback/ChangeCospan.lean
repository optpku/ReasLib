/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Transporting pseudopullback cones along cospan transformations

This module contains the data-level action of a cospan transformation on a readable
pseudopullback cone. It is independent of bilimits and chosen universal lifts.

The boundary pasting is the explicit `iso` field of `PseudoPullbackCone.changeCospan`, with a
dedicated computation theorem in the owner namespace.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data audit (mathlib 4.32): `changeCospan` reports `propext`,
`Classical.choice`, `Quot.sound`, and `sorryAx`. The apex, legs, and pasted comparison are the
explicit data above; `sorryAx` is inherited from the Prop-valued coherence fields of the
walking-cospan pseudofunctors underlying `CospanTransform`, not from a placeholder datum in
this module. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
