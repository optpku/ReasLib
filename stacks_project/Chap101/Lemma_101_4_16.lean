/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.ResidualGerbe
import StacksCheckRecall

/-!
# Separation axioms of residual gerbes

If an algebraic stack has a residual gerbe at a point, then DM, quasi-DM,
separated, and quasi-separated pass from the stack to the residual gerbe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.4.16 (1): if `X` is DM and `ι : Z ⟶ X` is a residual gerbe of
`X` at `x`, then `Z` is DM. -/

/- Lemma 101.4.16 (2): if `X` is quasi-DM and `ι : Z ⟶ X` is a residual gerbe
of `X` at `x`, then `Z` is quasi-DM. -/

/- Lemma 101.4.16 (3): if `X` is separated and `ι : Z ⟶ X` is a residual gerbe
of `X` at `x`, then `Z` is separated. -/

/- Lemma 101.4.16 (4): if `X` is quasi-separated and `ι : Z ⟶ X` is a residual
gerbe of `X` at `x`, then `Z` is quasi-separated. Absolute quasi-separatedness
is quasi-separatedness over `Spec ℤ` after Construction A, as in
Definition 101.4.2 (8). -/

end AlgebraicGeometry.AlgebraicStack
