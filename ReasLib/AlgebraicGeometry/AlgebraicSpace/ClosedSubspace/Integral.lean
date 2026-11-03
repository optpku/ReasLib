/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Subobject
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Separation

/-!
# Integral closed subspaces and irreducible closed subsets

Integral closed subobjects of a decent algebraic space correspond to irreducible
closed subsets of its space of points, with inverse given by reduced induced structures.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

end ClosedSubspace

namespace IntegralClosedSubspaces

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end IntegralClosedSubspaces

end AlgebraicGeometry.AlgebraicSpace
