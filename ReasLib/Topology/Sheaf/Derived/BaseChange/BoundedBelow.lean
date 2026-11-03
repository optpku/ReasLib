/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square.Exact
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaf.Derived.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.BaseChange
public import ReasLib.Topology.Sheaves.Pullback.Exactness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below base change for abelian sheaves

Inverse image of abelian sheaves is exact, so a direct-image/inverse-image square is a direct
specialization of the generic exact-horizontal right-derived square.  The public API exposes the
comparison equation and accepts concrete source isomorphisms when constructing data; it does not
select inverses from unfinished invertibility proofs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.BoundedBaseChange

open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square

variable {X X' Y Y' : TopCat.{u}}

end TopCat.Sheaf.BoundedBaseChange
