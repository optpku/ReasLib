/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ReducedFiber.Curve
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

/- Lemma 37.65.2 (Variant over curves): for a flat finite-type morphism to a
one-dimensional regular integral Nagata scheme, a finite function-field extension makes the
normalization of the induced base change smooth at every generic point of every fibre. -/

