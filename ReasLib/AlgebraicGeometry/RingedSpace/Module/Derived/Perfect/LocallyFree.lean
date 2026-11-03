/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite locally free models of perfect derived modules

The local-model properties in this file use the canonical derived restriction functor.  They do
not choose a global complex representative of a derived object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace LocalModel

end LocalModel

end AlgebraicGeometry.RingedSpace.ModuleDerived

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : AlgebraicGeometry.RingedSpace.{u}}

end SheafOfModules.IsFiniteLocallyFree
