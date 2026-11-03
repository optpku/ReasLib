/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.ClosedSubscheme
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.19.17 (1): a reduced equidimensional one-dimensional closed subscheme of a
locally algebraic equidimensional one-dimensional at-worst-nodal scheme is at-worst-nodal. -/

/- Lemma 53.19.17 (2): the scheme-theoretic intersection of `Y` with the closure of its open
complement is a disjoint union of spectra of finite separable extensions of `k`. -/

/- Lemma 53.19.17 (3): every point of the scheme-theoretic intersection of `Y` with the closure
of its open complement is a node of `X`. -/

/- Lemma 53.19.17 (4): the morphism from `Y` to `Spec(k)` is smooth at every point of the
scheme-theoretic intersection of `Y` with the closure of its open complement. -/

end AlgebraicGeometry.SchemeOverField
