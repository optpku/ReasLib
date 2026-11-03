/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars.Algebraicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace RestrictionOfScalars

universe u

/- Proposition 97.11.5: Let `S` be a scheme. Let `X ⟶ Z ⟶ B` be morphisms of
algebraic spaces over `S`. If `Z ⟶ B` is finite locally free then
`Res_{Z/B}(X)` is an algebraic space. -/

