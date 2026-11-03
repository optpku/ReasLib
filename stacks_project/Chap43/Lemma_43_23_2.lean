/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearProjection.GeneralPosition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/- Lemma 43.23.2 (1): if a closed subvariety `X ⊆ ℙ(V)` has dimension less than
`n - 1` and `x` is nonsingular, then on a nonempty open locus of closed projection
centers the induced map from `X` to its scheme-theoretic image is an isomorphism over
an open neighborhood of the image of `x`. -/

/- Lemma 43.23.2 (2): if a closed subvariety `X ⊆ ℙ(V)` has dimension `n - 1`
and `x` is nonsingular, then on a nonempty open locus of closed projection centers
the restricted projection is étale at `x`. -/

