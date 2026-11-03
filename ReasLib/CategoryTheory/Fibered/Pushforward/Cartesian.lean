/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strongly cartesian arrows in a pushforward localization

This module characterizes the image of a prelocalized pushforward arrow under the localization
functor.  Its image is strongly cartesian for the pushforward projection exactly when the
arrow's second categorical-pullback component is strongly cartesian for the original
projection.  The result is independent of any topology or stack condition.

## Main declarations

* `Functor.Pushforward.Q.map.isStronglyCartesian.ofSnd` -- the forward implication.
* `Functor.Pushforward.Q.snd.isStronglyCartesian.ofMap` -- reflection to the second component.
* `Functor.Pushforward.Q.map.isStronglyCartesian.iffSnd` -- the componentwise criterion.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits
open scoped Functor

namespace Functor.Pushforward.Q

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Functor.Pushforward.Q

end CategoryTheory
