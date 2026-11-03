/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Colimit.Representable.Counterexamples.FiniteInitialSegment
import StacksCheckRecall

@[expose] public section

/-!
# Finite Initial Segments and Representable Colimits

The reusable diagram, colimit calculation, and representable-colimit obstruction are owned by
ReasLib. This file records the three source-facing conclusions of the example.
-/

open CategoryTheory Opposite

namespace CategoryTheory.Limits.Types.FiniteInitialSegment

/- Example 19.2.1 (05NP): the sequential colimit of the nonempty finite initial segments is
canonically equivalent to `ℕ`. -/

/- Example 19.2.1 (05NP): the canonical map from `ℕ` to the colimit does not factor through any
single finite stage. -/

/- Example 19.2.1 (05NP): consequently the representable-colimit comparison for `ℕ` is not
surjective. -/

end CategoryTheory.Limits.Types.FiniteInitialSegment
