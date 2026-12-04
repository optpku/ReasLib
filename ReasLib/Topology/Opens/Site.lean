/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Spaces

/-!
# The site of open subsets

This module re-exports the Grothendieck topology and pretopology on the
category of open subsets of a topological space. A sieve or presieve covers
an open subset when the domains of its arrows cover that subset. The
pretopology induces the Grothendieck topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TopologicalSpace.Opens

end TopologicalSpace.Opens
