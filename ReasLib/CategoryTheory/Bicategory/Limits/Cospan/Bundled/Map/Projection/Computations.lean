/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Projection.Construction

/-!
# Computations for endpoint projections after mapping bundled cospans

The three projection comparisons have identity components.  Their forward and inverse naturality
cells are the corresponding unitor composites on the mapped vertex morphism.
-/

@[expose] public section

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Cospan

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']

end CategoryTheory.Bicategory.Cospan
