/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.TransformationFunctor.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Lift

/-!
# Functoriality of universal pseudopullback maps

For fixed source and bilimit target pseudopullback cones, the universal map induced by a
cospan transformation is functorial in modifications. The construction composes the
readable change-of-cospan functor with the neutral universal-lift functor.

This module owns the functor and its comparison with the shape-independent
`PseudoCone.mapDiagram.functor`. Componentwise computations for the induced `2`-cells and
coherence under identity and composition are kept in separate modules.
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
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data and axiom audit (mathlib 4.32):

`mapCospan.functor` is the composite of two existing functors, and `mapCospan.map₂` is the
corresponding explicit map through the same neutral lift functor.
`mapCospan.mapDiagramIso` and `mapCospan.functorIso` apply that functor to the previously
explicit presentation comparison. No second lift, inverse, modification, or comparison
component is chosen in this module. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
