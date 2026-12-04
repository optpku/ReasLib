/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor

/-!
# Derived tensor functors for modules on ringed spaces

This module re-exports the unbounded derived category of module sheaves on a ringed space
and the tensor product of its module sheaves. It also exports the ringed-site tensor
machinery and the general construction of derived tensor functors obtained by fixing
one tensor factor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

end AlgebraicGeometry.RingedSpace.ModuleDerived

end
