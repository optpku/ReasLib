/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.4.9: let `S` be a scheme. Let `X`, `Y` be algebraic spaces over `S`. Let
`X' ⊂ X` be an open subspace. Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S`.
Then `f` factors through `X'` if and only if `|f| : |Y| ⟶ |X|` factors through
`|X'| ⊂ |X|`. -/

