/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Coherence
import StacksCheckRecall

@[expose] public section

/-!
# Remarks 8.3.2 -- Diagonal and switched-overlap coherence

The canonical owner is the family-descent coherence API in ReasLib.  It is formulated through
the general `Pseudofunctor.DescentData.iso` comparison map, so it does not depend on the older
chapter-specific `DescentData'` encoding or on a particular chosen-pullback presentation.
-/

namespace CategoryTheory

/- The comparison isomorphisms themselves are reusable data; the following identities are their
coherence readouts. -/

/- Remarks 8.3.2 (1): the diagonal self-comparison is the identity. -/

/- Reversing an overlap comparison gives its symmetric comparison. -/

/- Remarks 8.3.2 (2): an overlap comparison followed by the comparison with switched legs is
the identity. -/

end CategoryTheory
