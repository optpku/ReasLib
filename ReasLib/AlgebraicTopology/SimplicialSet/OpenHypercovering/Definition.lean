/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Intersection

/-!
# Open hypercoverings

This module provides the data of a simplicial-indexed family of opens and the corresponding open
hypercovering condition.  The target is an arbitrary topological space; `TopCat` is only needed by
applications that turn the family into a simplicial topological space.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace SSet

variable {X : Type u} [TopologicalSpace X]
variable {I J K : SSet.{v}}

/-- A family of opens indexed by a simplicial set, with simplicial operators inducing inclusions
from source opens into target opens. -/
@[stacks 01H1 "simplicial family of opens"]
structure OpenFamily (X : Type u) [TopologicalSpace X] (I : SSet.{v}) where
  /-- The open associated to an indexed simplex. -/
  openAt {Δ : SimplexCategoryᵒᵖ} : I.obj Δ → Opens X
  /-- A simplicial operator sends the open at a source index into the open at its target index. -/
  map_le {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') (i : I.obj Δ) :
    openAt i ≤ openAt (I.map f i)

namespace OpenFamily

end OpenFamily

/-- A hypercovering of a topological space by a simplicial-indexed family of opens. -/
@[stacks 01H1 "open hypercovering data"]
structure OpenHypercovering (X : Type u) [TopologicalSpace X] where
  /-- The underlying simplicial set of indices. -/
  I : SSet.{v}
  /-- The open attached to every indexed simplex. -/
  family : OpenFamily X I
  /-- The degree-`0` opens cover the target space. -/
  zero_isOpenCover :
    TopologicalSpace.IsOpenCover
      (fun i : I.obj (op <| SimplexCategory.mk 0) ↦ family.openAt i)
  /-- Matching opens in degree `n + 1` cover every compatible prescribed degree-`n` intersection. -/
  succ (n : ℕ) :
    SSet.OpenHypercovering.BoundaryIntersection
      (fun i : I.obj (op <| SimplexCategory.mk n) ↦ family.openAt i)
      (fun j : I.obj (op <| SimplexCategory.mk (n + 1)) ↦ family.openAt j)

namespace OpenHypercovering

end OpenHypercovering

end SSet
