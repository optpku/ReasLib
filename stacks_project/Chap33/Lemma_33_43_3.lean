/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.DimensionOne
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.43.3: let `X` be a separated finite-type scheme over a field `k`. If
`topologicalKrullDim X ≤ 1`, then its structure morphism
`f : X ⟶ Spec (CommRingCat.of k)` is H-quasi-projective. -/

