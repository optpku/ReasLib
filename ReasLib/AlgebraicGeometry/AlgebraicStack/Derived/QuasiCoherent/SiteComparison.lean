/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.EtaleFppf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SmallSites

/-!
# Derived inverse image and lower shriek on quasi-coherent complexes

The lisse-étale and flat-fppf inclusions give exact module
inverse image `g^* = g⁻¹`. Passing to derived categories, restricting to
`D_{LQCoh^{fbc}}` and `D_QCoh` of the small sites, and factoring through the
parasitic Verdier quotient produces mutually inverse functors between
`D_QCoh(𝒪_X)` and small-site `D_QCoh`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty
open ComplexShape RingedSite.Cocontinuous
open CategoryTheory.Adjunction.TotalDerived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleModuleInverseImage

end lisseEtaleModuleInverseImage

namespace flatFppfModuleInverseImage

end flatFppfModuleInverseImage

end AlgebraicGeometry.AlgebraicStack
