/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.DimensionFormula
import StacksCheckRecall

/-!
# Dimension formula for dominant morphisms of integral algebraic spaces

A dominant locally finite-type morphism of integral algebraic spaces with
locally Noetherian target obeys the inequality
`dimension X ≤ dimension Y + residueFieldTrdegAt f x` at a generic point `x`.
If the morphism is proper, equality holds.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 72.15.2 -/

/- Lemma 72.15.2 -/

