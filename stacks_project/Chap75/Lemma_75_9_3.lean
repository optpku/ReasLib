/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Induction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 75.9.3: let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated
algebraic space over `S`. Let `P` be a property of the quasi-compact and
quasi-separated objects of `X_spaces,étale`. Assume that `P` holds for every affine
object of `X_spaces,étale`, and that for every elementary distinguished square
`(U ⊂ W, f : V ⟶ W)` such that `W` is a quasi-compact and quasi-separated object of
`X_spaces,étale`, `U` is quasi-compact, `V` is affine, and `P` holds for `U`, `V`, and
`U ×_W V`, then `P` holds for `W`. Then `P` holds for every quasi-compact and
quasi-separated object of `X_spaces,étale`, and in particular for `X`. -/

