/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticPullback
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SiteComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.Small
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison

/-!
# Derived quasi-coherent comparison for representable groupoid fibrations

A representing equivalence restricts to affine sites and induces a ringed-topos
comparison. Its derived inverse image identifies the quasi-coherent category
with sectionwise small cohomology with the native derived quasi-coherent category
of the representing algebraic space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty Opposite
open CategoryTheory.ModulesOnCategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (F : AlgebraicSpace S) (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
