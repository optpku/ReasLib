/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.UnderlyingSheaf
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology presheaves and sheaves on a ringed space

The cohomology presheaf is obtained by deriving the underlying additive presheaf functor.
Its sheafification is naturally the underlying additive cohomology sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat

/-- Additive presheaves on a topological space carry the standard derived-category model. -/
instance additivePresheafHasDerivedCategory (X : TopCat.{u}) :
    HasDerivedCategory (X.Presheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (HasDerivedCategory ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}))

/-- Additive sheaves on a topological space have their canonical abelian homology structure. -/
instance additiveSheafCategoryWithHomology (X : TopCat.{u}) :
    CategoryWithHomology (X.Sheaf AddCommGrpCat.{u}) :=
  CategoryTheory.categoryWithHomology_of_abelian

end TopCat

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

variable {X : RingedSpace.{u}}

set_option backward.privateInPublic true in
/-- Sheafifying the underlying presheaf of a module recovers its underlying sheaf. -/
private def underlyingSheafificationIso (X : RingedSpace.{u}) :
    moduleUnderlyingPresheaf X ⋙
        presheafToSheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} ≅
      moduleUnderlyingSheaf X :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (moduleUnderlyingSheaf X)
      (CategoryTheory.sheafificationNatIso
        (J := Opens.grothendieckTopology X.carrier) (D := AddCommGrpCat.{u})).symm ≪≫
    Functor.rightUnitor _

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

namespace AlgebraicGeometry.RingedSpaceCohomology

/-- `𝓗'[q](X, K)` is the canonical degree-`q` additive cohomology presheaf. -/
scoped notation:max "𝓗'[" q "](" X ", " K ")" =>
  AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology.presheaf X K q

/-- `𝓗[q](X, K)` is the degree-`q` additive cohomology sheaf. -/
scoped notation:max "𝓗[" q "](" X ", " K ")" =>
  AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology.sheaf X K q

end AlgebraicGeometry.RingedSpaceCohomology

end
