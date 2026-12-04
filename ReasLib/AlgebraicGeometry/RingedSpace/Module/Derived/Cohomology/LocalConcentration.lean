/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic

/-!
# Local concentration for derived modules

This module collects the cohomology of derived sheaves of modules on a ringed space,
stalkwise Tor-amplitude, and cohomological concentration in derived categories.
Cohomological concentration specifies a range of degrees outside which cohomology vanishes.
Stalkwise Tor-amplitude concerns the cohomological degrees of derived tensor products over
the local rings of the ringed space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace IsLocallyConcentrated

end IsLocallyConcentrated

end AlgebraicGeometry.RingedSpace.ModuleDerived
