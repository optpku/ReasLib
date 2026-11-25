module

public import Mathlib.Topology.Homotopy.Lifting
public import ReasLib.Topology.Covering.PathConnected

public section

open scoped unitInterval

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace IsPathConnectedCoveringMap

variable {p : E → B}

/-- For a path-connected covering map, a continuous path in the base and a point in the fiber
over its initial value determine a unique continuous lift starting at that point. -/
theorem existsUnique_liftPath (hp : IsPathConnectedCoveringMap p) (gamma : C(I, B)) (e : E)
    (h0 : gamma 0 = p e) :
    ∃! Gamma : C(I, E), p ∘ Gamma = gamma ∧ Gamma 0 = e := by
  -- Use the ordinary covering map's lift and characterize it by its projection and initial point.
  refine ⟨hp.isCoveringMap.liftPath gamma e h0, ?_, ?_⟩
  · exact ⟨hp.isCoveringMap.liftPath_lifts gamma e h0, hp.isCoveringMap.liftPath_zero gamma e h0⟩
  · intro Gamma hGamma
    exact (hp.isCoveringMap.eq_liftPath_iff' h0).2 hGamma

end IsPathConnectedCoveringMap
