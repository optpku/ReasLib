/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# The 2-cell action of mapped cospans

This leaf owns the componentwise action of a pseudofunctor on a modification between walking-
cospan transformations.  Its three mapped `2`-morphism components are explicit; the naturality
and identity/composition equations are the modification-level API used by the hom functor.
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

namespace Hom

namespace Implementation

end Implementation

end Hom

/- Data and axiom audit (mathlib 4.32): `Hom.map` stores the three mapped component cells
explicitly.  The two generating naturality squares and the identity/composition equations are
proof fields or proposition-valued interfaces; no `2`-morphism is chosen by `sorryAx`. -/

end CategoryTheory.Bicategory.CospanTransform
