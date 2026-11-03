/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Induction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 75.9.6: let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `W ⊂ X` be a quasi-compact
open subspace. Let `P` be a property of quasi-compact open subspaces of
`X`. Assume that `P` holds for `W`, and that for every elementary
distinguished square `(W1 ⊂ W2, f : V ⟶ W2)` such that `W1`, `W2` are
quasi-compact open subspaces of `X`, `W ⊂ W1`, `V` is affine, and `P`
holds for `W1`, then `P` holds for `W2`. Then `P` holds for `X`. -/

