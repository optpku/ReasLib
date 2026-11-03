/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BivariantClass.ProperPushforward

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

/- Lemma 82.26.7: In Situation 82.2.1 let `f : X ⟶ Y` and `g : Y ⟶ Z` be
morphisms of good algebraic spaces over `B`. Let `c ∈ A^p(X ⟶ Z)` and assume
`f` is proper. Then the rule sending a cartesian test square for `g` to
`α ↦ f'_*(c ∩ α)`, where `f'` is the base change of `f`, is a bivariant class
of degree `p` of `Y ⟶ Z`. -/

