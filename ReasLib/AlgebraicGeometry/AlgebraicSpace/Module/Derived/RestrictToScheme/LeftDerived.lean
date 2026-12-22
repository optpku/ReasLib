/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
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
