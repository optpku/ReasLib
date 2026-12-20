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
# Compact-subset shrinkings with prescribed intersections

This leaf owns the local compact Hausdorff shrinking statement whose output
controls a fixed finite tuple of members of an open family.
-/

@[expose] public section

open Set TopologicalSpace

universe u v

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A shrinking of an open family whose closures remain in the ambient opens and whose finite
tuple intersections lie in prescribed opens along a subset. -/
@[stacks 09UX "prescribed-intersection shrinking predicate"]
structure IsOpenShrinkingWithPrescribedIntersections
    (Z : Set X) (p : ℕ) (U : I → Opens X) (W : (Fin (p + 1) → I) → Opens X)
    (V : I → Opens X) : Prop extends IsTuplewiseOpenCover Z p W V where
  /-- The closure of each shrunken open lies in its ambient open. -/
  closure_subset (i : I) : closure (V i : Set X) ⊆ U i

namespace IsOpenShrinkingWithPrescribedIntersections

end IsOpenShrinkingWithPrescribedIntersections

end TopologicalSpace

namespace IsCompact

variable {X : Type u} [TopologicalSpace X] {I : Type v}

end IsCompact
