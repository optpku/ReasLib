/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.FilteredColimits
import StacksCheckRecall

@[expose] public section

/- Lemma 6.29.1 [009F]: on an opens site, the four section-comparison statements are instances of
the generic filtered-colimit results.  The finite-cover hypothesis is the site-theoretic
predicate `GrothendieckTopology.HasCofinalRefinement`, rather than a second TopCat-specific
encoding by open subsets and `Finset`s. -/

@[stacks 009F "cofinal finite quasi-compact-overlap coverings of an open"]
recall CategoryTheory.GrothendieckTopology.HasCofinalRefinement
