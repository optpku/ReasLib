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

/- Lemma 43.23.3: if `Z` is a strict closed subvariety of a strict closed subvariety
`X` of `ℙ(V)` and `x : Z` is nonsingular on `X`, then there is a nonempty Zariski-open
locus of closed projection centers such that the projection of `Z` is an isomorphism onto
its scheme-theoretic image over an open neighborhood of the image of `x`. -/

