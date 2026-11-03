/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.OpenImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.20.7: if `j : X ⟶ Y` is an open immersion of schemes of finite type over
`S`, then dualizing complexes `ωX` and `ωY` normalized relative to the same dualizing
complex `ωS` are canonically isomorphic after restricting `ωY` to `X`. -/

