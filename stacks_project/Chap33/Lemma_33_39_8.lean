/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.BaseChange

@[expose] public section

universe u

/- Lemma 33.39.8: Let `X` be a locally algebraic scheme over a field `k`, let
`K/k` be a field extension, and let `y` be a point of the base change mapping
to `x`. If `X` is geometrically reduced at `x` and both stalks are
one-dimensional, then the pointwise delta invariant at `x` is at most the
pointwise delta invariant at `y`. -/

