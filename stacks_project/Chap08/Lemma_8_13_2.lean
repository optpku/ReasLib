/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Equivalence
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 8.13.2

The localization theorem is owned by `StackOver.Localization` in ReasLib. The two direct strict
pseudofunctors formalize Constructions A and B; their strict-inverse statement is the
source-faithful owner, with biequivalence statements as downstream companions.
-/

namespace CategoryTheory

/- The two sides are stacks on the slice site and the strict slice over the representable stack. -/

/- Constructions A and B are the direct strict pseudofunctors between these two bicategories. -/

/- The direct computation API exposes the source data without requiring consumers to unfold
the two presentation changes or manipulate endpoint transports. -/

/- Lemma 8.13.2 (04WV): the two constructions are strict inverses. -/

/- Each direction is consequently a biequivalence. -/

end CategoryTheory
