/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Topology.IrreducibleComponents.AtPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing

/-!
# Geometric unibranchness of algebraic spaces

An algebraic space is geometrically unibranch at a point when every étale scheme chart
through that point is geometrically unibranch there. The global property is the pointwise
condition at every point of `|X|`. This is consistent with the corresponding notions for
schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricallyUnibranchAt

end GeometricallyUnibranchAt

namespace IsGeometricallyUnibranch

end IsGeometricallyUnibranch

section

open TopologicalSpace EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end

end AlgebraicGeometry.AlgebraicSpace
