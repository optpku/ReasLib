/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus

@[expose] public section

open AlgebraicGeometry

universe u

/- Definition 44.6.3: let `k` be a field and let `X` be a smooth projective geometrically
irreducible curve over `k`. The genus of `X` is `dim_k H¹(X, 𝒪_X)`. -/

