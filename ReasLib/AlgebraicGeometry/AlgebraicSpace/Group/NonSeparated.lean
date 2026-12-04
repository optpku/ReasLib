/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Group algebraic spaces and separation

This module gathers the theory of group objects over a base algebraic space, including
the group structure on their scheme-valued points. It re-exports finite type and
separation conditions for morphisms of algebraic spaces, together with fields
and the prime spectrum construction for working over field bases.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.GroupAlgebraicSpace

end AlgebraicGeometry.GroupAlgebraicSpace
