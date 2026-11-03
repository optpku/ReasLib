/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.CompactOpen.Neighborhood
public import ReasLib.Topology.Constructible.Retrocompact
public import ReasLib.Topology.Sheaf.Cohomology.CompactOpen.Difference
public import ReasLib.Topology.Sheaf.Cohomology.CompactOpen.Intersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology near a compact subset of a spectral space

This leaf specializes the generic compact-open intersection comparisons to the canonical
compact-open neighbourhoods of a compact subset.  Compact subsets remain bundled as `Compacts`,
while companion theorems retain the set-and-property form used by source statements.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.CompactOpen.Specializing

variable {X : TopCat.{u}}

namespace Sdiff

end Sdiff

end TopCat.Sheaf.Cohomology.CompactOpen.Specializing
