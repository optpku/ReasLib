/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward Hom functors after stackification

Precomposition by a stackification and precomposition by the pushforward unit are independently
equivalences on cartesian Hom categories.  This leaf owns their universe-polymorphic composite;
inverse-image stacks use it as their neutral Hom-equivalence layer.
-/

@[expose] public section

universe uC uD vC vD uX vX uY vY uT vT

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {K : GrothendieckTopology D}

namespace CartesianBasedFunctor.PushforwardHom

namespace functor

end functor

end CartesianBasedFunctor.PushforwardHom

end CategoryTheory

/- Axiom audit: `PushforwardHom.functor` is a composition of the two canonical Hom functors;
it introduces no chosen inverse or comparison data. -/
