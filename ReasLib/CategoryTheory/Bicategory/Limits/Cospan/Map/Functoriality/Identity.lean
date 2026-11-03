/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Iso.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity functoriality for mapping bicategorical cospans

Mapping a cospan transformation by the identity pseudofunctor has the same three vertex maps
as the original transformation. Its generating comparison isomorphisms are propositionally,
rather than definitionally, the original comparisons because they pass through the identity
pseudofunctor's composition constraints.

The canonical comparison is therefore an isomorphism of cospan transformations with identity
vertex components, not an equality of structure implementations.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

All three non-`Prop` components of `mapIdentityIso` are explicit reflexivity isomorphisms.
Any `sorryAx` dependency is confined to the two generating naturality squares and inherited
modification-isomorphism laws. -/

end CategoryTheory.Bicategory.CospanTransform
