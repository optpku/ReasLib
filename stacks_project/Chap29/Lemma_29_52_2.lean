/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFormula
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 29.52.2: if `f : X ⟶ S` is locally of finite type, `S` is locally Noetherian,
`x : X` has image `s = f x`, and `E` is the maximum of the transcendence degrees
`trdeg_{κ(f ξ)} κ(ξ)` over the generic points `ξ` of the irreducible components of `X`
containing `x`, then
`dim (𝒪_{X, x}) + trdeg_{κ(s)} κ(x) ≤ dim (𝒪_{S, s}) + E`, equivalently
`dim (𝒪_{X, x}) ≤ dim (𝒪_{S, s}) + E - trdeg_{κ(s)} κ(x)`. -/

