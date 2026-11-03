/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Spec.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

/- Lemma 61.3.8: for a ring `A` with `X = Spec A`, the functor sending an
`A`-algebra whose structure map identifies local rings to `Spec` of that algebra,
viewed in topological spaces over `X`, is fully faithful. -/

