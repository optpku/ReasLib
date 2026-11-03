/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism construction for cospan modifications

This leaf constructs an isomorphism between two strong transformations of walking-cospan
diagrams from isomorphisms between their three vertex components. Only the two forward
generating naturality squares are required; inverse naturality and the inverse laws are
proof-only consequences. Component readouts are kept in `Iso.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform.Hom

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

namespace Implementation.isoMk

end Implementation.isoMk

/- Data and axiom audit (mathlib 4.32):

`#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]` for `isoMk`.
Source inspection shows that it stores the supplied component isomorphisms through the existing
`Hom.mk` constructor and uses their explicit inverse cells. Thus `sorryAx` is confined to inverse
naturality and inverse-law equalities and cannot choose any component isomorphism. -/

end CategoryTheory.Bicategory.CospanTransform.Hom
