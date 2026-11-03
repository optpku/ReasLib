/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.StrictTransform
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 38.33.5: the scheme-theoretic image of the canonical lift of a quasi-compact
morphism to `X' ×_S Y` and the strict transform of its image in `X ×_S Y` have the same
canonical ideal sheaf in `X' ×_S Y`. -/

