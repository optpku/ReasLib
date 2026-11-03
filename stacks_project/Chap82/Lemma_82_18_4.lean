/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernCycle.Geometric
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom

universe u

/- Lemma 82.18.4: In Situation 82.2.1 let `X / B` be good. Let `L` be an
invertible `𝒪_X`-module. Let `Y ⊂ X` be a closed subspace with
`dim_δ(Y) ≤ k + 1` and let `s` be a regular section of `L|_Y`. Then
`c1(L) ∩ [Y]_{k+1} = [Z(s)]_k` in `CH_k(X)`. -/

