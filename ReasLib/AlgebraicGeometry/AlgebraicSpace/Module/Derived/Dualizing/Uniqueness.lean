/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dualizing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor

/-!
# Dualizing complexes and derived tensor products

This module reexports the étale-local framework for dualizing complexes and the tensor
constructions for complexes of modules on the small étale site of an algebraic space.
These imports provide the setting for comparing dualizing complexes by derived tensor product.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.DerivedCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
