/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Thickening
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.14.3 (1): a thickening and an affine morphism with common source
have a pushout in the category of schemes. -/

/- Lemma 37.14.3 (2): the canonical morphism from the target of the affine
morphism to the pushout is a thickening. -/

/- Lemma 37.14.3 (3): the canonical pushout square is also cartesian. -/

/- Lemma 37.14.3 (4): on every open of the canonical pushout, its section ring
is the pullback of the corresponding section rings on `Y` and `X'` over `X`. -/

