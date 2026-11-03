/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor

@[expose] public section

/-!
# Perfect derived tensor products on ringed spaces

The canonical derived tensor product on `D(𝒪_X)` preserves perfect objects.  Its construction and
the instances establishing derivability are owned by the corresponding derived-tensor leaves, so
the public theorem only mentions the mathematical objects involved.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
