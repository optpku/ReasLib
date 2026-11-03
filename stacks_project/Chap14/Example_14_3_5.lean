/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.LowDegree
import StacksCheckRecall

/-!
@stack 016E
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe v u

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] (f : Arrow C)
variable [f.HasCechNerve]

/- Example 14.3.5 (016E) (1): the Cech nerve of a morphism with the required iterated
pullbacks. -/
@[stacks 016E "Example 14.3.5 (1)"]
#check (f.cechNerve : SimplicialObject C)

#check (f.augmentedCechNerve : SimplicialObject.Augmented C)

/- Example 14.3.5 (016E) (2): simplex operators reindex the coordinates of the iterated
pullback. -/

/- Example 14.3.5 (016E) (3): degree zero is canonically the source of the arrow. -/

/- Example 14.3.5 (016E) (4): degree one, with its two coordinate projections, is the
pullback of the arrow along itself. -/

/- Example 14.3.5 (016E) (5): the zeroth face is the second projection. -/

/- Example 14.3.5 (016E) (6): the first face is the first projection. -/

/- The inverse degree-zero comparison recovers both face maps from the pullback projections. -/

/- Example 14.3.5 (016E) (7): the degree-zero degeneracy is diagonal in the first
coordinate. -/

/- Example 14.3.5 (016E) (8): the degree-zero degeneracy is diagonal in the second
coordinate. -/

end CategoryTheory.Arrow
