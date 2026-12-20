/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Lattice
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet.Tuple
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching indices for simplicial hypercoverings

This module owns the finite tuple of face conditions that defines a matching index.  It is purely
combinatorial and has no topological hypotheses.
-/

@[expose] public section

open CategoryTheory Opposite

universe v w

namespace SSet

namespace OpenHypercovering

variable {n : ℕ} {In : Type v} {In1 : Type w}

namespace Boundary

/-- The canonical compatible boundary-tuple type attached to a simplicial index set. -/
@[stacks 01H1 "compatible boundary tuple"]
abbrev Tuple (I : SSet.{v}) {n : ℕ} :=
  CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple
    ((SSet.truncation n).obj I)

/-- Compatibility of a proposed simplicial boundary, using the canonical matching-tuple
predicate for the truncation of the index simplicial set. -/
@[stacks 01H1 "compatible boundary of an open hypercovering"]
abbrev Compatible (I : SSet.{v}) {n : ℕ}
    (face : Fin (n + 2) → I.obj (op <| SimplexCategory.mk n)) : Prop :=
  CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple.Compatible
    ((SSet.truncation n).obj I) face

namespace Compatible

end Compatible

end Boundary

/-- The level-`n + 1` indices whose faces agree with a prescribed family of level-`n` indices. -/
@[stacks 01H4 "matching indices for a finite intersection"]
abbrev MatchingIndices
    (d : Fin (n + 2) → In1 → In) (i : Fin (n + 2) → In) :=
  { j : In1 // ∀ a : Fin (n + 2), d a j = i a }

namespace MatchingIndices

namespace finTwoEquiv

end finTwoEquiv

end MatchingIndices
end OpenHypercovering
end SSet
