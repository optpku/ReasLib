/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeCup
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Injective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact.Degree
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.BoundedBelow
public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison

/-!
# Hodge Gysin maps and cup products

This module compares the coefficient-module presentation of Hodge cohomology with ordinary
sheaf cohomology, and records the identity of the ordinary Gysin image of a restricted class
with the Hodge cup product against the image of the unit class.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  ComplexShape TopologicalSpace Scheme.Hom
open Functor.RightDerived.Homotopy
open SheafOfModules.RingedSite.ExteriorPower

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

namespace Gysin

/-- The coefficient ringed space underlying relative Hodge cohomology. -/
abbrev hodgeCoefficientSpace (f : X ⟶ S) : RingedSpace.{u} :=
  (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom).toRingedSpace

end Gysin

end AlgebraicGeometry.Scheme.DeRham

end
