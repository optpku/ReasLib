/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.CategoryTheory.Filtration.Indexed
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Koszul
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject.AddCommGrp
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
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

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

namespace Gysin

/-- The coefficient ringed space underlying relative Hodge cohomology. -/
abbrev hodgeCoefficientSpace (f : X ⟶ S) : RingedSpace.{u} :=
  (RingedSpace.pullbackCoefficients f.toLRSHom.toShHom).toRingedSpace

end Gysin

end AlgebraicGeometry.Scheme.DeRham

end
