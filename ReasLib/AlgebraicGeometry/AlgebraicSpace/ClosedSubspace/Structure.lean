/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support

/-!
# Algebraic space structures on closed subsets

A closed subset of the points of an algebraic space may carry many algebraic space structures,
each realized by a closed subspace with that underlying point-set.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace ClosedSubspaceStructure

end ClosedSubspaceStructure

end AlgebraicGeometry.AlgebraicSpace
