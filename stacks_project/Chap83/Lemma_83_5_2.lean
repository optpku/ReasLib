/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Orbit
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 83.5.2: if `P` is a pre-equivalence relation of algebraic spaces over `B`,
then the `R`-orbit of a point `u` of `|U|` equals the set of points `u'` of `|U|`
for which there exists `r` of `|R|` with `Points.map P.s.left r = u` and
`Points.map P.t.left r = u'`. -/

/- Membership in the `R`-orbit of `u` under a pre-equivalence relation is equivalent to
the existence of a point `r` of `|R|` with `Points.map P.s.left r = u` and
`Points.map P.t.left r = u'`. -/

