/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ChernExactSequence

/-!
# Additivity of total Chern classes

In Situation 82.2.1, a short exact sequence `0 ⟶ E₁ ⟶ E ⟶ E₂ ⟶ 0` of
finite locally free sheaves of ranks `r₁`, `r₁ + r₂`, `r₂` yields
`c(E) = c(E₁) * c(E₂)` in `A^*(X)`.
-/

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ChernClass
open scoped BigOperators

universe u

/- Lemma 82.30.3: The total Chern class of a finite locally free short exact
sequence is the product of the total Chern classes of its endpoints. -/

