/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.IdealQuotient
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.Monoidal.Closed.Triangulated
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic

/-!
# Derived Hom and conormal modules

This module re-exports tools for studying conormal modules of ideal sheaves, including
ideal-quotient constructions, internal Hom of module sheaves, and derived internal Hom.
It also brings together derived tensor products, external tensor products on schemes, and
cohomology sheaves, along with shift and t-structure results for computing shifted morphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open RingedSpace
open SheafOfModules.RingedSite.InternalHom
open DerivedCategory MonoidalClosed ModuleDerived
open DerivedCategory.ShiftedHom.Boundary
open AlgebraicGeometry.Scheme.Modules.Kunneth.SingleSheaf
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSubobject

end AlgebraicGeometry.RingedSpace.IdealSubobject
