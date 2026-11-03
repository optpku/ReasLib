/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 42.26.3 (1): for a proper dominant morphism of integral schemes of equal relative
dimension, the pushforward of the divisor cycle of a pulled-back nonzero meromorphic section is
the function-field degree times its original divisor cycle. -/

/- Lemma 42.26.3 (2): proper pushforward of first-Chern intersection with the fundamental
cycle equals the function-field degree times the corresponding intersection on the target. -/

/- Lemma 42.26.3 (3): the degree multiple of first-Chern intersection on the target is first
Chern intersection with the pushforward of the source fundamental cycle. -/

