/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sets.BaseChangeNhds
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Category.TopCat.Subset
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf cohomology near a compact subset

This leaf uses Mathlib's bundled compact subsets and their filtered category of open
neighbourhoods.  It owns the canonical comparison from the colimit of neighbourhood cohomology
to the cohomology of the restricted sheaf on the compact subspace.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits
open scoped Topology

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.CompactSubset

variable {X : TopCat.{u}}

end TopCat.Sheaf.Cohomology.CompactSubset
