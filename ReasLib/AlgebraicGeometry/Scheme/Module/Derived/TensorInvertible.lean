/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Derived tensor products and invertible sheaves

This module re-exports the derived tensor product for modules on ringed
spaces, its interface for perfect complexes, and invertible module sheaves
on schemes.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.IsPerfect

end AlgebraicGeometry.RingedSpace.ModuleDerived.IsPerfect
