/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth

/-!
# Finite irreducible components on compact opens of algebraic stacks

Finiteness of irreducible components on compact opens can be tested on a smooth
scheme atlas, on all smooth schemes or algebraic spaces, or on the point spaces
of quasi-compact smooth algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace forallSmoothSpaceFiniteComponents

end forallSmoothSpaceFiniteComponents

namespace finiteIrreducibleComponentsOnSmoothCompact

end finiteIrreducibleComponentsOnSmoothCompact

namespace HasFiniteIrreducibleComponentsOnCompactOpens

end HasFiniteIrreducibleComponentsOnCompactOpens

end AlgebraicGeometry.AlgebraicStack
