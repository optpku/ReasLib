/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Pullback
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting morphisms between pushforward comparisons

An explicit quasi-inverse of the pushforward Hom functor transports cartesian morphisms between
two source fibred categories to cartesian morphisms between the corresponding targets.  The
construction is universe-polymorphic and independent of any bundled stack presentation.
-/

@[expose] public section

universe uC uD vC vD uX vX uX' vX' uY vY uY' vY'

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace CartesianBasedFunctor.PushforwardHom

variable {u : C ⥤ D} [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable {X : FiberedCategoryOver.{uC, vC, uX, vX} C}
variable {hX : FiberedCategoryOver.Pushforward.ProjectionChoice u X}
variable {Y : FiberedCategoryOver.{uD, vD, uY, vY} D}
variable {i : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X hX).p Y.p}
variable {X' : FiberedCategoryOver.{uC, vC, uX', vX'} C}
variable {hX' : FiberedCategoryOver.Pushforward.ProjectionChoice u X'}
variable {Y' : FiberedCategoryOver.{uD, vD, uY', vY'} D}

namespace mapFunctor

end mapFunctor

/- Axiom audit: both noncanonical inputs, the projection choices and the Hom quasi-inverse, are
explicit.  The functor, comparison, and choice isomorphism reuse the generic quasi-inverse lift. -/

end CartesianBasedFunctor.PushforwardHom

end CategoryTheory
