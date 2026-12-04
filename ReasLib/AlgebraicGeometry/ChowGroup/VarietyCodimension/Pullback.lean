/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.CycleGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.CycleGroup.ExteriorProduct.Intersection
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.CycleGroup.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Graph
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Product
public import ReasLib.AlgebraicGeometry.Scheme.Variety.ProjectiveProper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties

/-!
# Graphs for pullback on codimension Chow groups

For a morphism of schemes over a field, `graph` identifies its graph with a
morphism from the source scheme to the underlying scheme of the product.
The imports bring together the cycle intersections, exterior products, and
Chow group operations used in the graph construction of pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.VarietyCodimension

/-- The graph of a morphism of varieties, viewed inside their product. -/
noncomputable abbrev graph {k : Type u} [Field k]
    {X Y : SchemeOverField k} (f : X ⟶ Y) : X.left ⟶ (X ⨯ Y).left :=
  Over.graph f ≫ (Over.prodLeftIsoPullback X Y).inv

end AlgebraicGeometry.ChowGroup.VarietyCodimension
