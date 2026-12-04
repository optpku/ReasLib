/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.GeometricOrbit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Lambda

/-!
# Geometric orbits and finite type morphisms

This module re-exports weak equivalence of slice points and equivalence of geometric points
after passing to an extension field, together with their orbit sets. It also re-exports
locally finite type and finite type morphisms of algebraic spaces and the residue-field
cardinal bound defined using an étale scheme atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open scoped Cardinal

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

end AlgebraicGeometry.AlgebraicSpace.PreRelation
