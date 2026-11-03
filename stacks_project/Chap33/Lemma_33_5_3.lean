/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.MaximalIdeal

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 33.5.3: with `Y = X ×_{Spec(k)} Spec(K)` and `x = (pullback.fst f ι) y`, if
`dim(𝒪_{X, x}) = dim(𝒪_{Y, y})` and `κ(x) ⊗[k] K` is reduced, then
`𝔪_x 𝒪_{Y, y} = 𝔪_y`. The reducedness hypothesis holds, for example, when `κ(x)/k` or `K/k`
is separable. -/

