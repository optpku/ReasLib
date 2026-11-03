/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 68.13.6: Let `S` be a scheme. Let `X` be an algebraic space over `S`.
Let `x ∈ |X|`. The residual space of `X` at `x` is the monomorphism `Z_x ⟶ X`
constructed in Lemma 68.13.5. -/

