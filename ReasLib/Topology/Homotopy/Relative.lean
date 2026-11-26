module

public import Mathlib.Topology.Homotopy.Path

public section

namespace ContinuousMap.HomotopyRel

/-- The track of the fixed point of a singleton-relative homotopy is the constant path after
transporting both endpoints to a common basepoint. -/
theorem evalAt_singleton_cast_eq_refl
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {x : X} {y : Y}
    (H : f.HomotopyRel g ({x} : Set X)) (hf : f x = y) (hg : g x = y) :
    (H.evalAt x).cast hf.symm hg.symm = Path.refl y := by
  -- The relative condition says the entire track of `x` stays at the initial endpoint.
  have hx : x ∈ ({x} : Set X) := by
    simp
  ext t
  simp [ContinuousMap.HomotopyRel.eq_fst, hx, hf]

end ContinuousMap.HomotopyRel
