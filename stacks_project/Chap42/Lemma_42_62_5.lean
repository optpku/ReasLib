/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Diagonal

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChowGroup AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules

universe u

/- Lemma 42.62.5: Let `k` be a field and let `X` be an integral scheme smooth over `k`.
Let `Y`, `Z` be integral closed subschemes of `X`. Set
`d = dim Y + dim Z - dim X`. If `dim (Y ∩ Z) ≤ d` and the stalks of `Y` and of `Z`
at every point `ξ` of `Y ∩ Z` with `δ(ξ) = d` are Cohen–Macaulay, then
`[Y] · [Z] = [Y ∩ Z]_d` in `CH_d(X)`, where the product is the cap of the Chow
exterior product by the canonical Gysin class of the diagonal, of degree `dim X`,
formed from the normal sheaf of `Δ`. -/

