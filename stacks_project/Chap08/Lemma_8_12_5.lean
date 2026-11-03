/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.12.5 (tag 04WF): under the stated finite-limit and preservation hypotheses, the
vertical strongly-cartesian denominator class admits a right calculus of fractions. The
definition, membership criterion, and multiplicativity instance are reusable prerequisites. -/
#check @Functor.pushforwardFractions

#check @Functor.Pushforward.ProjectionChoice
#check @Functor.Pushforward.projection
#check @Functor.pushforwardProjection

end CategoryTheory
