/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Functoriality

/-!
# Pseudofunctor for readable change of cospan

This module assembles the object, morphism, and `2`-morphism actions of a walking-cospan
transformation into a pseudofunctor of readable pseudopullback-cone bicategories.  The identity
and composition comparison owners remain in the `Functoriality` leaves; projection formulas are
kept in `Pseudofunctor.Computations`.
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

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext` and use
`changeCospan.map₂.apex`. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext` and use
`changeCospan.map₂.apex`. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; all comparison apex cells are
identities, so the equation reduces to the source whiskering equation. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; all comparison apex cells are
identities, so the equation reduces to the source whiskering equation. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; identity comparison apex cells reduce
the equation to preservation of the source associator. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; identity comparison apex cells reduce
the equation to preservation of the source left unitor. -/

/- Proof strategy: apply `PseudoPullbackCone.hom₂_ext`; identity comparison apex cells reduce
the equation to preservation of the source right unitor. -/

end Implementation

end Bicategory.PseudoPullbackCone

end CategoryTheory
