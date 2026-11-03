/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Birational
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 67.47.8: Let `S` be a scheme. Let `X` and `Y` be algebraic spaces over `S`
with `|X|` and `|Y|` irreducible. Then `X` and `Y` are birational if and only if there
are nonempty open subspaces `U ⊂ X` and `V ⊂ Y` which are isomorphic as algebraic
spaces over `S`. -/

