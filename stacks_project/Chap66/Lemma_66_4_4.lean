/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.4.4: let `S` be a scheme. Let `X` be an algebraic space over `S`. Let
`f : T ⟶ X` be a morphism from a scheme to `X`. Then `f` is surjective according to
Spaces, Definition 65.5.1 if and only if `|f| : |T| ⟶ |X|` is surjective. -/

