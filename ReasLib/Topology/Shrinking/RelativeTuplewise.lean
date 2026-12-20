/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Shrinking.Controlled

/-!
# Relative tuplewise shrinkings

This leaf owns the compact-subset shrinking API with relative closure control
under pairwise separation of points of the compact subset.
-/

@[expose] public section

open Set TopologicalSpace

universe u v

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A shrinking of an open family with ambient containment, relative closure control, and
prescribed finite tuple intersections along a compact subset. -/
@[stacks 0CY5 "relative tuple-intersection shrinking predicate"]
structure IsRelativeTuplewiseShrinking
    (Z : Set X) (p : ℕ) (U : I → Opens X) (W : (Fin (p + 1) → I) → Opens X)
    (V : I → Opens X) : Prop extends IsTuplewiseOpenCover Z p W V where
  /-- Each shrunken open lies in the corresponding ambient open. -/
  subset (i : I) : (V i : Set X) ⊆ U i
  /-- The closure of each shrunken open meets the compact subset inside its ambient open. -/
  closure_inter_subset (i : I) : closure (V i : Set X) ∩ Z ⊆ U i

end TopologicalSpace

namespace IsCompact

variable {X : Type u} [TopologicalSpace X] {I : Type v}

end IsCompact
