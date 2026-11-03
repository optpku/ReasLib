/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Presentation
import StacksCheckRecall

@[expose] public section

/-!
# Definition 8.3.1

The source presentation chooses pairwise and triple overlaps.  The reusable owner is split into
the canonical descent-data object and a thin chosen-overlap presentation; the chapter entry is a
recall block so it cannot introduce a second descent-data hierarchy.
-/

namespace CategoryTheory

/- Chosen pairwise and triple overlaps provide the literal textbook presentation. -/
#check @SemiRepresentableFamily.Over.OverlapPresentation

#check @Presieve.HasPairwisePullbacks
#check @SemiRepresentableFamily.Over.HasTripleOverlaps
#check @SemiRepresentableFamily.Over.OverlapPresentation.ofChosenTriples

/- Definition 8.3.1 (026B): the canonical descent-data category packages its objects, their
cocycle condition, and compatible morphisms without making overlap choices part of the owner. -/

/- The chosen-overlap category and its equivalence expose the source's literal presentation. -/

end CategoryTheory
