/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.MaximalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualizingModule

/-!
# Support and dimension for dualizing modules

This module re-exports dualizing modules on ringed spaces, stalkwise depth
conditions, and the support of a scheme module, defined by its nonzero stalks.
It also exposes the union of irreducible components on which the generic-point
value of a dimension function is greatest.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace RingedSpace.ModuleDerived.IsDualizingModule

end RingedSpace.ModuleDerived.IsDualizingModule
end AlgebraicGeometry
