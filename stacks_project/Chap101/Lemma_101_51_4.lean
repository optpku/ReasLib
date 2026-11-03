/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.ClosedImmersion
import StacksCheckRecall

/-!
# Closed points via residual gerbes

On a locally Noetherian algebraic stack, a point is closed if and only if its
residual-gerbe monomorphism is a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack

open scoped Bicategory

universe u

/- Lemma 101.51.4: Let `X` be a locally Noetherian algebraic stack. Let
`x ∈ |X|` with residual gerbe `ι : Z ⟶ X` (Lemma 101.31.3). Then `x` is a
closed point of `|X|` if and only if `ι` is a closed immersion. -/

/- If a residual-gerbe monomorphism is a closed immersion, then the marked
point is a closed point of `|X|`. -/

