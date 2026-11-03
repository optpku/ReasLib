/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ChernFiltration

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ChernClass
open AlgebraicGeometry.AlgebraicSpace.OperationalChow
open scoped BigOperators

universe u

/- Lemma 82.30.4: In Situation 82.2.1 let `X / B` be good. Let `L i`,
`i = 1, …, r` be invertible `𝒪_X`-modules. Let `E` be a locally free
`𝒪_X`-module of rank `r` endowed with a filtration
`0 = E 0 ⊂ ⋯ ⊂ E r = E` such that `E i / E (i - 1) ≅ L i`. Then
`c(E) = ∏_{i = 1}^r (1 + c₁(L i))` in `A^*(X)`. -/

