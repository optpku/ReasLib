/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.LocallyFinsupp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.DeltaDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.IrreducibleComponents

/-!
# Associated cycles of closed subspaces of algebraic spaces

This file defines the multiplicity of an irreducible component of a closed subspace
and the multiplicity-weighted `k`-cycle associated to that subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end ClosedSubspace

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicSpace
