/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.Topology.Sober.IrreducibleComponent

/-!
# Dimensions of closed subsets of algebraic spaces

The dimension of an irreducible closed subset is the relative dimension function
at its generic point. Dimensions extend to arbitrary closed subsets by taking
suprema over irreducible components, and to closed subspaces through their supports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}

end Hom

end AlgebraicGeometry.AlgebraicSpace
