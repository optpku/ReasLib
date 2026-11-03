/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 66.34.1: if `S` is a scheme, `X` is an algebraic space over `S`, and an
abstract group `G` acts freely on `X` via `ρ : G →* Aut X`, then the fppf sheaf
associated to `T ↦ X(T)/G` is an algebraic space. -/

