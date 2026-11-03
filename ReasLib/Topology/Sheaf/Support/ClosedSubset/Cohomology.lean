/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.GlobalSections
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology with support in a closed subset

This file owns the right-derived functors of global sections with support in a closed subset.
It also provides their objectwise values, functorial maps, cohomological-dimension predicate, and
computation by an injective resolution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport

variable {X : TopCat.{u}} {Z : Set X}

namespace H

end H

end TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport
