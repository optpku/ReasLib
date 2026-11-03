/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Basic

/-!
# Object computations for readable change of cospan

This leaf exposes the object action of `changeCospan.pseudofunctor` and the resulting apex,
legs, and comparison isomorphism.  Morphism and coherence calculations live in the sibling
`Map` and `Coherence` leaves.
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

/- Proof strategy: unfold `changeCospan.pseudofunctor` and its explicit prelax core. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.obj` and `changeCospan.pt`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.obj` and `changeCospan.fst`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.obj` and `changeCospan.snd`. -/

/- Proof strategy: rewrite with `changeCospan.pseudofunctor.obj` and `changeCospan.iso`. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
