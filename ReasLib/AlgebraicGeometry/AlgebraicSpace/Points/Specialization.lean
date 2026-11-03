/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteAbove
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import Mathlib.Topology.Inseparable

/-!
# Specializations along étale morphisms

For an étale morphism from a scheme to an algebraic space, a generalization of
the image of a point lifts to a generalization of that point when the affine
étale chart and self-pullback fibres over the generalization are finite.
In particular, generalizations lift when the algebraic space is decent.
Two scheme points in the same fibre over a decent algebraic space related by
specialization are equal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
