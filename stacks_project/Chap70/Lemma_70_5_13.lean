/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Separated
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.13: let `Y` be a quasi-separated algebraic space over `S`, and let
`X = lim_i X_i` be a directed limit of quasi-compact quasi-separated algebraic
spaces over `Y` with affine transition morphisms. If the limit structure morphism
`X ⟶ Y` is separated, then the stage structure morphisms `X_i ⟶ Y` are separated
for all sufficiently large `i`. -/

