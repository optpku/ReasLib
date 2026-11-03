/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries.Inequalities
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 53.3.5 (1): the dimension of a linear series on a proper curve with only constant
global functions is at most its degree. -/

/- Lemma 53.3.5 (2): equality between the dimension and degree of a linear series on such a
curve forces the first cohomology of the structure sheaf to vanish. -/

/- Lemma 53.3.5 (3): equality between the dimension and degree of a linear series on such a
curve forces the genus to be zero. -/

