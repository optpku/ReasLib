/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SqrtNegT
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry CategoryTheory

/- Exercise 111.34.2: there is no nonempty open `U ⊆ S` and morphism
`σ : U.toScheme ⟶ X` such that `σ ≫ π = U.ι`. -/

