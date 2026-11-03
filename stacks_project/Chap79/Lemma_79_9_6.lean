/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.FieldPoints

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace

universe u

/- Lemma 79.9.6: in Situation 79.9.2, every point `r` of `|R|` lifts after restriction
along some algebraically closed extension `k'/k` to a morphism `r' : Spec(k') ⟶ R'`
that maps to `r` under `R' ⟶ R`, with `s' ∘ r'` and `t' ∘ r'` automorphisms of
`Spec(k')`.
-/

