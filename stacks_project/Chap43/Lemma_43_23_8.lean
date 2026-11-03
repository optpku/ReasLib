/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.ProperIntersection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open ProjectiveSpace.VectorSpace
open ProjectiveEndomorphism

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Nontrivial V]

/- Lemma 43.23.8: if the closed subvarieties `X` and `Y` of `ℙ(V)` intersect
properly, `X ≠ ℙ(V)`, and `X ∩ Y` is nonempty, then a nonempty open subset of
`ℙ((End(V))∨)` has its closed points swept out by lines through `[id_V]` on which
every `[g]` is defined along `X` and the closed image `g(X)` intersects `Y`
properly. Membership of `[g]` in a quotient-defined line is expressed by
factorization of evaluation through the line quotient. -/

