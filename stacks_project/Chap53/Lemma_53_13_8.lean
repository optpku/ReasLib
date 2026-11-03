/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries.Inseparable

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

/- Lemma 53.13.8: a linear series on a smooth proper curve in characteristic `p > 0`
either contains a pencil whose associated morphism to the projective line is generically
étale, or admits a linear series of degree at most `d / p` on the first Frobenius twist. -/

