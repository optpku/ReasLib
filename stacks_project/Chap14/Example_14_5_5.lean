/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.LowDegree
import StacksCheckRecall

/-!
@stack 016N
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe v u

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] (f : Arrow C)
variable [f.HasCechConerve]

/- Example 14.5.5 (016N) (1): the Cech conerve of a morphism with the required iterated
pushouts. -/
@[stacks 016N "Example 14.5.5 (1)"]
#check (f.cechConerve : CosimplicialObject C)

#check (f.augmentedCechConerve : CosimplicialObject.Augmented C)

/- Example 14.5.5 (016N) (2): simplex operators reindex the components of the iterated
pushout. -/

/- Example 14.5.5 (016N) (3): degree zero is canonically the target of the arrow. -/

/- Example 14.5.5 (016N) (4): degree one, with its two component coprojections, is the
pushout of the arrow along itself. -/

/- Example 14.5.5 (016N) (5): the zeroth coface is the second coprojection. -/

/- Example 14.5.5 (016N) (6): the first coface is the first coprojection. -/

/- The inverse degree-zero comparison recovers both cofaces from the pushout coprojections. -/

/- Example 14.5.5 (016N) (7): the degree-zero codegeneracy is the identity on the first
component. -/

/- Example 14.5.5 (016N) (8): the degree-zero codegeneracy is the identity on the second
component. -/

end CategoryTheory.Arrow
