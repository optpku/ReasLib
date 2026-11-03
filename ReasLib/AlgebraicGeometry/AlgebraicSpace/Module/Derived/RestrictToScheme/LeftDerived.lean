/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-! # Total left-derived restriction to an underlying scheme

Restriction of modules to the underlying scheme induces a total left-derived functor
whenever its homotopy-category functor admits a left-derived functor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}}

/-- The Zariski derived category of a scheme agrees with the derived category of modules
on the underlying ringed space. -/
theorem derivedCategory_modules_eq_ringedSpace (X : Scheme.{u}) :
    DerivedCategory X.Modules = RingedSpace.ModuleDerived X.toRingedSpace := rfl

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
