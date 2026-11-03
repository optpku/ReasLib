/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.IntervalSplit.Injective
import StacksCheckRecall

@[expose] public section

/-!
# Equation 13.26.13.3

The interval-presentation predicate is the formal owner of the decomposition
`I ≅ ⨁ p, I_p` and its tail filtration.  The underlying filtered object, its stage formula, and
the canonical stage isomorphism are exposed separately for downstream computations.
-/

namespace CategoryTheory.FilteredObject.IntervalSplit

/- Equation 13.26.13.3 (`015T`): a finite filtered-injective object admits an injective interval
presentation. -/

/- The presentation predicate owns the finite interval, injective summands, and filtered
isomorphism occurring in the equation. -/

/- The canonical presentation has the interval biproduct as its underlying object. -/

/- Its `p`-th filtration stage is the canonical tail subobject. -/

/- The tail subobject is canonically the biproduct of the summands indexed by `q ≥ p`. -/

end CategoryTheory.FilteredObject.IntervalSplit
