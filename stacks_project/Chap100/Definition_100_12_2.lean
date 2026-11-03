/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Definition 100.12.2: let `X` be a locally Noetherian algebraic stack over a scheme `S`.
Let `x` be a point of `|X|`. For a presentation `P : Presentation X` (Definition 94.16.5)
whose object space is a scheme and a point `u` mapping to `x`, the dimension
`dimensionAt x` of `X` at `x` is the element of `ℤ ∪ {∞}` given by
`dimensionDiff (dimensionAt u) (fiberDimensionAt s (e u))`, equivalently
`Presentation.dimensionDiffAt`, in the notation of Lemma 100.12.1. -/

