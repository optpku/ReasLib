/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.GenericFiber

@[expose]
public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 93.17.1: For a proper flat family over `Spec (PowerSeries k)` with a Cohen–Macaulay,
equidimensional special fibre of dimension `d`, containment of `PowerSeries.X ^ (n - 1)` in the
`d`th Fitting ideal of the `n`th infinitesimal fibre implies smoothness of the generic fibre. -/

