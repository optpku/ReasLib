/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.GroupScheme.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion
public import ReasLib.CategoryTheory.Monoidal.Grp.Factorization
public import ReasLib.Topology.IrreducibleComponents.Equiv

/-!
# The identity irreducible component as a subgroup

This file constructs the group operations on the identity irreducible component of a group
scheme over an algebraically closed field and records compactness and translation properties.
-/

@[expose] public section

open CategoryTheory
open MonoidalCategory MonObj CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
