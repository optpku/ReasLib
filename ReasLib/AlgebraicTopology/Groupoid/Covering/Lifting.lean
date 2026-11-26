module

public import ReasLib.AlgebraicTopology.FundamentalGroupoid
public import ReasLib.AlgebraicTopology.Groupoid.Covering
import ReasLib.CategoryTheory.Groupoid.Covering.Lifting

universe u v w

open CategoryTheory FundamentalGroupoid

namespace IsPathConnectedCoveringMap

variable {E : Type u} {B : Type v} {X : Type w}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  {p : E → B} [PathConnectedSpace X]

/-- For a path-connected covering map `p : E → B` and a continuous map `f : C(X, B)`
from a path-connected space, the induced functor of `f` has a unique lift through the
induced covering functor of `p` that sends `mk x` to the chosen fiber object `e₀.1`
exactly when the vertex-group image of the induced functor of `f` at `mk x` is contained
in the vertex-group image of the induced covering functor at `e₀.1`, transported along
`e₀.2`. -/
public theorem existsUnique_fundamentalGroupoidLift_iff
    (hp : IsPathConnectedCoveringMap p) (f : C(X, B)) (x : X)
    (e₀ : hp.fundamentalGroupoidMap.Fiber ((FundamentalGroupoid.map f).obj (mk x))) :
    (∃! g : FundamentalGroupoid X ⥤ FundamentalGroupoid E,
      g ⋙ hp.fundamentalGroupoidMap = FundamentalGroupoid.map f ∧
        g.obj (mk x) = e₀.1) ↔
      ((FundamentalGroupoid.map f).mapVertexGroup (mk x)).range ≤
        e₀.2 ▸ (hp.fundamentalGroupoidMap.mapVertexGroup e₀.1).range := by
  exact Functor.IsCovering.existsUnique_lift_iff_mapVertexGroup_range_le
    hp.fundamentalGroupoidMap_isCovering (f := FundamentalGroupoid.map f) (mk x) e₀

end IsPathConnectedCoveringMap
