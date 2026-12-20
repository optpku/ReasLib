/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.Noetherian.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.ProperIntersection
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle
public import ReasLib.AlgebraicGeometry.CycleGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product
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
