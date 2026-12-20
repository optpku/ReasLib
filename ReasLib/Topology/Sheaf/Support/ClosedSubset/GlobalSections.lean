/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Topology.Sheaf.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global sections with support in a closed subset

This file owns the underived global-sections-with-support functor for abelian sheaves. It is the
canonical composite of the closed-support functor, pushforward from the closed subspace, and
global sections on the ambient space.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport

variable {X : TopCat.{u}} {Z : Set X}

/-- Global sections with support in the closed subset `Z` of an abelian sheaf. -/
@[stacks 0A39 "global sections with support in a closed subset"]
abbrev functor (hZ : IsClosed Z) : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  SectionsWithSupport.functor hZ ⋙
    Sheaf.pushforward AddCommGrpCat.{u} (TopCat.subsetInclusion Z) ⋙
    CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}

end TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport
