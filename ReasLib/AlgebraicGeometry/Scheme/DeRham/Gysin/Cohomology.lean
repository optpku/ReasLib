/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.KoszulRegular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero

/-!
# Imports for Gysin maps on de Rham cohomology

This module collects the comparison of algebraic forms with exterior powers,
regular immersions, and the setting for local cohomology computed using Koszul
complexes. It also re-exports module pushforward along closed immersions and
cohomological comparisons for derived global sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite RingedSpace Scheme.Hom SheafOfModules.RingedSite TopologicalSpace
open RingedSpace.ModuleDerived
open SheafOfModules.ClosedSubset SheafOfModules.ClosedSubset.SupportedDerived
open SheafOfModules.RingedSite.ExteriorAlgebra
  SheafOfModules.RingedSite.ExteriorPower
  Scheme.Hom.LocalCohomology
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DeRham.Gysin

variable {Z X S : Scheme.{u}}

end Scheme.DeRham.Gysin
end AlgebraicGeometry

end
