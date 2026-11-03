/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Dimension of an algebraic space

The dimension of an algebraic space is the supremum of its étale-local dimensions at points.
This is not the topological Krull dimension of the space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace dimensionAt

end dimensionAt

end AlgebraicGeometry.AlgebraicSpace
