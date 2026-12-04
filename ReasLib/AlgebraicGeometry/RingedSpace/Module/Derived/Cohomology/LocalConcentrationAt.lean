/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.LocalConcentration

/-!
# Local concentration for derived modules at a point

This module re-exports the local concentration API for derived sheaves of modules on
a ringed space. The exports include cohomology of derived modules, cohomological
concentration in a range of degrees, and Tor-amplitude tested on stalks.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace IsLocallyConcentratedAt

end IsLocallyConcentratedAt
end AlgebraicGeometry.RingedSpace.ModuleDerived
