/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Counterexamples.TwoClosedPoints.Sheaf
import StacksCheckRecall

/-!
# Example 6.29.2

The reusable construction is owned by
`TopCat.Counterexample.TwoClosedPoints`.  This source file records the textbook's
integer-valued specialization and its nine labelled conclusions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open TopCat.Counterexample.TwoClosedPoints
open TopCat.Counterexample.TwoClosedPoints.Tail

namespace Example_6_29_2

/- Example 6.29.2 (1): the stalk of the tail sheaf at `ξ_m` is zero when `m < n`. -/

/- Example 6.29.2 (2): every generic-point stalk of the colimit tail sheaf is zero. -/

/- Example 6.29.2 (3): the eventual colimit of integer-valued tail products is nonzero. -/

/- Example 6.29.2 (4): the first closed-point stalk of the colimit tail sheaf is the eventual
tail-product colimit. -/

/- Example 6.29.2 (5): the second closed-point stalk of the colimit tail sheaf is the eventual
tail-product colimit. -/

/- Example 6.29.2 (6): the colimit tail sheaf is the biproduct of the two skyscraper sheaves. -/

/- Example 6.29.2 (7): global sections of the colimit tail sheaf are the binary biproduct of the
eventual colimit with itself. -/

/- Example 6.29.2 (8): the colimit of the stagewise global sections is the eventual tail-product
colimit. -/

/- Example 6.29.2 (9): global sections do not preserve the filtered colimit of the integer-valued
tail sheaf system. -/

end Example_6_29_2
