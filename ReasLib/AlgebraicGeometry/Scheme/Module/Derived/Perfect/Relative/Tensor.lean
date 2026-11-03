/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor

/-!
# Relative perfectness and derived tensor products on schemes

This file gives preservation results for perfectness relative to a flat, locally finitely
presented morphism of schemes.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsPerfect

end AlgebraicGeometry.Scheme.ModuleDerived.IsPerfect
