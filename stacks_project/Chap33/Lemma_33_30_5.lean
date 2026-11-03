/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.RationalPoint

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.30.5: for a normal variety `X` over a field `k`, an open subscheme `U` of affine
`n`-space over `k`, two `k`-rational points `p` and `q` of `U`, and an invertible module `ℒ` on
`X ×ₖ U`, the restrictions of `ℒ` along `p` and `q` are isomorphic. -/

