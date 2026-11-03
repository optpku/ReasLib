/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Copower

/-!
# Copowers and objectwise coskeletons

A right Kan extension from truncated simplicial degrees turns maps from a constant copower
indexed by `K` into maps from the copower indexed by `sk n K`.  The universal-property layer
accepts any explicit right Kan presentation; the chosen-coskeleton layer specializes it using
the canonical presentation supplied by `SimplicialObject.Truncated.coskeleton`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.copower

variable {C : Type u} [Category.{v} C]

namespace truncation

end truncation

namespace coskeleton

end coskeleton

end CategoryTheory.SimplicialObject.copower
