/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap81.Situation_81_10_6_FormalGlueing
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Situation 81.10.6: standing formal-glueing setup over a base scheme `S`. A
quasi-compact and quasi-separated morphism `f : Y ⟶ X` of algebraic spaces over `S`
and a finite-presentation closed immersion `i : Z ⟶ X` are given, with
`inverseImageTo f i` an isomorphism and `f` flat at every point of
`pointsImage (inverseImageι f i)`. The derived opens are
`closedImmersionComplement i` and `closedImmersionComplement (inverseImageι f i)`,
and `restrictToComplement f i` fills the commutative square. -/

