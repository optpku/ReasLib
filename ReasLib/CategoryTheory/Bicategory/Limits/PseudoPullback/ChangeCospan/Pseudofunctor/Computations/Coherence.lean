/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Computations.Map

/-!
# Coherence computations for readable change of cospan

This leaf exposes the identity and composition comparisons of
`changeCospan.pseudofunctor`, including their apex components.  It depends on the action leaf but
does not add another pseudofunctor owner.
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

/- Proof strategy: unfold `changeCospan.pseudofunctor` and read its `mapId` field. -/

/- Proof strategy: unfold `changeCospan.pseudofunctor` and read its `mapComp` field. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.mapId` and
`changeCospan.mapId.hom.apex`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.mapId` and
`changeCospan.mapId.inv.apex`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.mapComp` and
`changeCospan.mapComp.hom.apex`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.mapComp` and
`changeCospan.mapComp.inv.apex`. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
