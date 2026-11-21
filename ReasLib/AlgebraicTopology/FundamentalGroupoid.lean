module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Category.TopCat.Opens

@[expose] public section

universe u v

open CategoryTheory
open Path.Homotopic.Quotient
open scoped FundamentalGroupoid

namespace FundamentalGroupoid

/-- A functor out of an open subspace's fundamental groupoid identifies the
morphisms represented by endpoint-fixed homotopic paths. -/
theorem map_eq_of_homotopic_paths
    {X : Type u} [TopologicalSpace X]
    (U : TopologicalSpace.Opens (TopCat.of X))
    {C : Type v} [Category C]
    (F : πₓ (TopCat.of U) ⥤ C)
    {x y : U} {p q : Path x y}
    (h : Path.Homotopic p q) :
    F.map (fromPath ⟦p⟧) = F.map (fromPath ⟦q⟧) := by
  exact congrArg F.map ((fromPath_eq_iff_homotopic p q).2 h)

end FundamentalGroupoid
