module

public import ReasLib.Topology.Covering.PathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

/-- A universal covering map is surjective, every point of the base has a path-connected evenly
covered neighborhood, and the total space is simply connected. -/
def IsUniversalCoveringMap (p : E → X) : Prop :=
  IsPathConnectedCoveringMap p ∧ SimplyConnectedSpace E

namespace IsUniversalCoveringMap

variable {p : E → X}

/-- A universal covering map is a path-connected covering map. -/
theorem isPathConnectedCoveringMap (hp : IsUniversalCoveringMap p) :
    IsPathConnectedCoveringMap p := hp.1

/-- A universal covering map is surjective. -/
theorem surjective (hp : IsUniversalCoveringMap p) : Function.Surjective p :=
  hp.1.surjective

/-- A universal covering map is a covering map in the sense of `IsCoveringMap`. -/
theorem isCoveringMap (hp : IsUniversalCoveringMap p) : IsCoveringMap p :=
  hp.1.isCoveringMap

/-- The total space of a universal covering map is simply connected. -/
theorem simplyConnectedSpace (hp : IsUniversalCoveringMap p) : SimplyConnectedSpace E := hp.2

end IsUniversalCoveringMap
