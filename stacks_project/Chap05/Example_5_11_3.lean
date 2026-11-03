/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.TailInterval
import StacksCheckRecall

@[expose] public section

/-!
# Example 5.11.3

The tail-topology interval is reusable Krull-dimension infrastructure.  Its
topology data, Noetherian instance, and endpoint codimension API are owned by
`ReasLib.Topology.KrullDimension.TailInterval`.
-/

/- The explicit carrier and its canonical topology are available downstream. -/
#check @TailTopologyUnitInterval
#check @TailTopologyUnitInterval.topology

/- Example 5.11.3 (1): positive-index tails generate the topology. -/
@[stacks 02I5 "tail-topology unit interval"]
#check @TailTopologyUnitInterval.openTail

/- Example 5.11.3 (2): open sets are empty, whole, or tails. -/

/- Example 5.11.3 (3): closed sets have the stated initial-interval classification. -/

/- Example 5.11.3 (4): the tail-topology interval is Noetherian. -/

/- Example 5.11.3 (5): the displayed proper closed initial intervals are irreducible. -/

/- Example 5.11.3 (6): the endpoint `{0}` is an irreducible closed subset. -/

/- Example 5.11.3 (7): that endpoint has infinite codimension. -/

