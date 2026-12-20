/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.StructureMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching tuples of truncated simplicial sets

This file owns the explicit type of compatible face tuples for a truncated simplicial set,
together with its coordinate maps, functoriality, and degeneracies. It is independent of matching
limits and coskeletons.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u

namespace CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily

namespace Tuple

/-- Pointwise compatibility of a proposed tuple of faces in a truncated simplicial set. -/
@[stacks 0189 "compatible tuple of simplices"]
def Compatible {n : ℕ} (U : SSet.Truncated.{u} n)
    (face : Fin (n + 2) → U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n))) : Prop :=
  match n with
  | 0 => True
  | m + 1 =>
      ∀ i j : Fin (m + 2), i ≤ j →
        U.δ j (face i.castSucc) = U.δ i (face j.succ)

namespace Compatible

end Compatible

end Tuple

/-- The explicit type of compatible `(n + 2)`-tuples of `n`-simplices. -/
@[stacks 0189 "matching tuple of a truncated simplicial set"]
structure Tuple {n : ℕ} (U : SSet.Truncated.{u} n) where
  /-- The `i`-th face in the tuple. -/
  face (i : Fin (n + 2)) : U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n))
  /-- The tuple satisfies the pairwise face compatibility equations. -/
  compatible : Tuple.Compatible U face

attribute [stacks 0189 "matching tuple face"] Tuple.face
attribute [stacks 0189 "matching tuple compatibility"] Tuple.compatible

namespace Tuple

variable {n : ℕ} {U : SSet.Truncated.{u} n}

/-- The `i`-th face projection from the explicit matching-tuple type. -/
@[stacks 0189 "matching tuple face projection"]
def π (U : SSet.Truncated.{u} n) (i : Fin (n + 2)) :
    Tuple U ⟶ U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n)) :=
  ↾fun x ↦ x.face i

namespace functor

end functor

namespace functor

end functor

end Tuple

end CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily
