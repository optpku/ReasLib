/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Hom.Construction

/-!
# Composition coherence for changing cospan

This module records the composition comparison for the action of a walking-cospan
transformation on readable pseudopullback-cone morphisms.  The apex component remains an
identity cell, so the comparison isolates exactly the readable cone-presentation coherence.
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

namespace Implementation

/- Proof strategy: expand `changeCospan.fac`; cancel presentation isomorphisms and use the
generic `ColaxCostructuredArrow.postcompose.mapComp` comparison. -/

/- Proof strategy: use the inverse generic `ColaxCostructuredArrow.postcompose.mapComp` comparison through
the same presentation conjugations. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; every apex component is an
identity. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; every apex component is an
identity. -/

end Implementation

/- Proof strategy: unfold `changeCospan.mapComp` and its forward helper, then apply
`PseudoPullbackCone.hom₂Mk_map₂`. -/

/- Proof strategy: unfold `changeCospan.mapComp` and its inverse helper, then apply
`PseudoPullbackCone.hom₂Mk_map₂`. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
