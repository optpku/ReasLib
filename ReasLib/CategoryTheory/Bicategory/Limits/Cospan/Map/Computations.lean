/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for mapped cospan transformations

This leaf exposes the five generator-level readouts of the concrete transformation map.  Keeping
these proposition-valued equations separate lets construction-only consumers depend only on
`Map.Basic`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- The following equations are the componentwise `1`-cell computations associated with the
walking-cospan presentation in Tag 003O. -/

end CategoryTheory.Bicategory.CospanTransform
