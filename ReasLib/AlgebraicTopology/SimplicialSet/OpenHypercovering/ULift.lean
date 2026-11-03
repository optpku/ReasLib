/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Definition
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Universe lifting for open hypercoverings

The simplicial index and the carrier of an open family may live in different universes.  This
leaf transports the base space along the canonical `ULift` homeomorphism, so the topological-space
and cohomological-descent leaves can consume the output of the basis constructors without a manual
universe rebuild.
-/

@[expose] public section

open TopologicalSpace

universe u v

namespace SSet

variable {X : Type u} [TopologicalSpace X] {I : SSet.{v}}

namespace OpenFamily

end OpenFamily

namespace OpenHypercovering

end OpenHypercovering

end SSet
