/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.SmoothLocus
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.25.7: let `X` be a reduced scheme that is locally of finite type over a field `k`.
Then `X` is geometrically reduced over `k` if and only if `X` contains a dense open subscheme
that is smooth over `k`. -/

