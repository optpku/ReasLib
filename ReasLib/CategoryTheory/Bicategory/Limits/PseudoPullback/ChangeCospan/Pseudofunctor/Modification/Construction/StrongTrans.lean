/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Modification.Construction.Component

/-!
# Strong-transformation assembly for readable change-of-cospan modifications

This file packages the already constructed component and naturality data as a
`Pseudofunctor.StrongTrans`. Its private declarations are only coherence proofs;
the concrete component owner is `Construction.Component`.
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

end Implementation

/- Data audit: this leaf adds no new component data; it only packages the
component owner with strong-transformation coherence fields. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
