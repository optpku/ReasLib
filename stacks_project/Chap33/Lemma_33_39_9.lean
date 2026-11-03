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

/- Lemma 33.39.9: Let `X` be a locally algebraic scheme over a field `k`, let
`K/k` be a field extension, and let `y` be a point of the base change mapping
to `x`. If the stalk at `x` is reduced and one-dimensional, the residue fields
in its normalization fiber are separable over `k`, and the stalk at `y` is
one-dimensional, then the pointwise delta invariants at `x` and `y` agree. -/

