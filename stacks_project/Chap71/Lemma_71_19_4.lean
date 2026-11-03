/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.CommonRefinement
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.19.4: let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `U ⊂ X` be a quasi-compact open
subspace. Let `bᵢ : Xᵢ ⟶ X` be a finite family of `U`-admissible blowups.
There exists a `U`-admissible blowup `b : X' ⟶ X` which factors through every
`bᵢ`, and each comparison `X' ⟶ Xᵢ` is a `U`-admissible blowup. -/

