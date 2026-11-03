/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ChernTensor

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped BigOperators MonoidalCategory

universe u

/- 82.29.1.1: In Situation 82.2.1, for good `X / B`, a finite locally free
`𝒪_X`-module `E` of rank `r`, and an invertible `𝒪_X`-module `L`, the identity
`c_i(E ⊗ L) = ∑ j, Nat.choose (r + j - i) j • c_{i-j}(E) * c_1(L)^j`
holds in Chow cohomology `A^*(X)` of `X` relative to `f` and `δ`. -/

