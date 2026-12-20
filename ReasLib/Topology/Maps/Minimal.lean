/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Minimal surjections

The condition that no proper closed subset of the source still maps onto the target occurs in
Gleason-style arguments and in cardinal bounds for covers.  It is bundled with surjectivity, but
not with continuity: continuity is an independent hypothesis of consumers that need it.
-/

@[expose] public section

universe u v

open Cardinal Function Set

/-- A surjection that does not remain surjective after restriction to any proper closed subset of
its source. -/
@[stacks 08YL "minimal surjections"]
structure IsMinimalSurjective {X : Type u} {Y : Type v} [TopologicalSpace X]
    (f : X → Y) : Prop where
  /-- The map is surjective. -/
  surjective : Surjective f
  /-- No proper closed subset of the source maps onto the target. -/
  image_ne_univ_of_proper_isClosed (Z : Set X) (hZ : Z ≠ univ) (hZclosed : IsClosed Z) :
    f '' Z ≠ univ

namespace IsMinimalSurjective

variable {X : Type u} {Y : Type v} [TopologicalSpace X] {f : X → Y}

end IsMinimalSurjective
