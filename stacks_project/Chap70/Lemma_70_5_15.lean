/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Finite
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.15: let `Y` be a quasi-compact quasi-separated algebraic space over
`S`, and let `X = lim_i X_i` be a directed limit of quasi-compact quasi-separated
algebraic spaces over `Y` with finite transition morphisms. If every stage
morphism `X_i ⟶ Y` is locally of finite type and the limit structure morphism
`X ⟶ Y` is integral, then the stage structure morphisms `X_i ⟶ Y` are finite
for all sufficiently large `i`. -/

