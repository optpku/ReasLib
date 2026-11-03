/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Spectral
import StacksCheckRecall

/-!
# Open spectral coverings of algebraic stacks with quasi-compact diagonal

An algebraic stack whose absolute diagonal is quasi-compact has an open covering
of its space of points by spectral spaces, and in particular that space is sober.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open TopologicalSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.30.3 (1): Let `X` be an algebraic stack whose diagonal is quasi-compact.
Then there is an open covering `|X| = ⋃ i, U i` with each `U i` spectral. -/

/- Lemma 101.30.3 (2): In particular, if `X` is an algebraic stack whose diagonal is
quasi-compact, then `|X|` is a sober topological space. -/

/- Every irreducible closed subset of `Points X` has a unique generic point when the
absolute diagonal of `X` is quasi-compact. -/

/- A quasi-separated algebraic stack admits an open covering of `|X|` by spectral
spaces. -/

/- The space of points of a quasi-separated algebraic stack is Kolmogorov. -/

/- The space of points of a quasi-separated algebraic stack is quasi-sober. -/

end AlgebraicGeometry.AlgebraicStack
