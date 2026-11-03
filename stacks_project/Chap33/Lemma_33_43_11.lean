/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.DimensionOne
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 33.43.11: let `X` be a separated scheme of finite type over a field `k`. If
`topologicalKrullDim X.left ≤ 1` and no one-dimensional reduced irreducible component is proper
over `k`, then `X.left` is affine. -/

