/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor

/-!
# Relative perfectness and derived tensor products

This module re-exports perfectness and relative perfectness for derived modules on
algebraic spaces, together with tensor totalization for complexes of small étale
module sheaves and the derived tensor product with a fixed right factor.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.IsPerfect

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.IsPerfect
