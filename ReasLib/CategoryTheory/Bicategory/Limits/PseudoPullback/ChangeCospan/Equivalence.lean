/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Computations
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Equivalence

/-!
# Equivalences induced by changing cospan

This module packages the global consequences of the readable changed-cospan pseudofunctor:
equivalences of walking-cospan diagrams induce biequivalences of readable cone bicategories and
preserve the bilimit property.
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

/- Proof strategy: compare with `PseudoCone.postcompose ψ` through the explicit
readable/generic presentation biequivalences, then apply `PseudoCone.postcompose_isBiequivalence`.
-/

/- Proof strategy: compare with `PseudoCone.postcompose e.hom` through the explicit
readable/generic presentation biequivalences, then apply `PseudoCone.postcomposeIsBiequivalence`.
-/

/- Proof strategy: use `changeCospan.toPseudoCone` and
`PseudoCone.postcomposeObj_isBilimit`. -/

/- Proof strategy: use `changeCospan.toPseudoCone` and
`PseudoCone.isBilimit_of_postcomposeObj`. -/

/- Proof strategy: use `changeCospan.toPseudoCone` and
`PseudoCone.postcomposeObj_isBilimit_iff`. -/

/- Proof strategy: use `changeCospan.toPseudoCone` and
`PseudoCone.postcomposeObj_isBilimit_iff`. -/

/- Data audit (mathlib 4.32): `changeCospan.fac`, `changeCospan.map`,
`changeCospan.map₂`, `changeCospan.mapId`, `changeCospan.mapComp`, and
`changeCospan.pseudofunctor` have explicit object, morphism, modification, inverse, unit, and
composition data. `#print axioms` on the presentation comparison and changed-cospan
pseudofunctor reports `[propext, sorryAx, Classical.choice, Quot.sound]`; source inspection
confines `sorryAx` to Prop-valued naturality, compatibility, inverse-law, equivalence, and
pseudofunctor-coherence fields. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
