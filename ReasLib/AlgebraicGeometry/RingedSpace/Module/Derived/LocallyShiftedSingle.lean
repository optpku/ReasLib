/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.LocallyConstant.Clopen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived

/-!
# Clopen fibers and derived restriction

This module re-exports the construction of clopen fibers of locally constant
natural-valued functions. It also re-exports derived categories of modules on open
subspaces and the restriction of derived objects to those subspaces.
-/

@[expose] public section

open CategoryTheory DerivedCategory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace IsLocallyShiftedSingle

end IsLocallyShiftedSingle
end AlgebraicGeometry.RingedSpace.ModuleDerived
