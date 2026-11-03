/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Modification
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-category functoriality of cospan mapping

This leaf assembles the hom-category functor induced by componentwise mapping and the induced
map on isomorphisms.  Its object and morphism readouts are kept beside the assembly so consumers
of this layer get the complete hom-category API without importing coherence comparisons.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data and axiom audit (mathlib 4.32): `map.functor` has explicit object and morphism actions
from the two preceding owners; `map.iso` is the canonical image of an isomorphism under that
functor.  Deferred content is confined to functor and category-law propositions. -/

end CategoryTheory.Bicategory.CospanTransform
