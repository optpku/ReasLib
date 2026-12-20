/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Limit
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Successor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching maps of simplicial objects

This leaf owns the canonical comparison from a simplicial object to the coskeleton of its
truncation. Site-theoretic hypercovering conditions specialize this neutral construction.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject

open Opposite
open CategoryTheory.Limits
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

/-- The canonical degree-`n + 1` comparison from a simplicial object to the coskeleton of its
`n`-truncation. -/
@[stacks 01G5 "simplicial matching map"]
noncomputable abbrev matchingMap (K : SimplicialObject C) (n : ℕ)
    [Truncated.HasCoskeletons C n] :
    K.obj (op <| SimplexCategory.mk (n + 1)) ⟶
      ((cosk n).obj K).obj (op <| SimplexCategory.mk (n + 1)) :=
  ((coskAdj n).unit.app K).app (op <| SimplexCategory.mk (n + 1))

namespace matchingMap

end matchingMap

end CategoryTheory.SimplicialObject
