/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries.Pencil
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 53.3.4: the morphism to the projective line associated to a linear series
`g : LinearSeries X _ d 1` is either nonconstant of degree at most `d`, or factors through
a closed point; in the latter case the canonical map `k → Γ(X, 𝒪_X)` is not bijective. -/

