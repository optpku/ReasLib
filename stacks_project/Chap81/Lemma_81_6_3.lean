/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 81.6.3 (1): base change along the canonical thickening–affine pushout gives a
functor from algebraic spaces over the pushout to compatible pairs over `Y` and `X'`. -/

/- Lemma 81.6.3 (2): base change sends schemes over the pushout to schemes over `Y`. -/

/- Lemma 81.6.3 (3): base change sends schemes over the pushout to schemes over `X'`. -/

/- Lemma 81.6.3 (4): a compatible pair is sent to the overlap pushout
`V ⨿_{(V ×_Y X)} U'` in algebraic spaces over the canonical pushout. -/

/- Lemma 81.6.3 (5): pushout gluing is left adjoint to base change. -/

/- Lemma 81.6.3 (6): pushout gluing of a compatible pair of schemes is a scheme. -/

