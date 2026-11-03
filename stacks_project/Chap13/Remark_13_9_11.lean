/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.HomotopyCategory.DegreewiseSplit.Strictification
import StacksCheckRecall

@[expose] public section

/-!
# Remark 13.9.11

The Stacks Project obtains the obstruction from a ring of dual numbers.  The reusable library
exposes a concrete instance over `ZMod 4`, with `epsilon = 2`, together with its row, chosen
degreewise splitting, three vertical maps, and the homotopy witnessing the left square.  The
existential formulation remains available as a compatibility view of this explicit example.
-/

namespace CochainComplex

@[stacks 014J]
#check @CategoryTheory.ShortComplex.IsMiddleMapStrictifiable

end CochainComplex
