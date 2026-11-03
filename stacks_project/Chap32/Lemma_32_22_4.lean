/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation
import StacksCheckRecall

/-!
# Lemma 32.22.4

The tail-system and finite-type approximation API is owned by
`ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation`.

@stack 0CNR
-/

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 32.22.4: a morphism between quasi-separated finite-type schemes over a directed affine
limit descends to the associated finite-presentation approximation systems on a common tail, and
any two such descents inducing the original morphism agree on a sufficiently late tail. -/

