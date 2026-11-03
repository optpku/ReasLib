/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.Ext.Representation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.ExtRepresentability
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.BaseChange

/-!
# Base change of Ext representations

This module records preservation of pseudo-coherent Ext representations under cartesian base
change of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory DerivedCategory.TStructure
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace ProjectionFormula
namespace RepresentsExt

end RepresentsExt
end ProjectionFormula
end ModuleDerived
end Scheme
end AlgebraicGeometry
