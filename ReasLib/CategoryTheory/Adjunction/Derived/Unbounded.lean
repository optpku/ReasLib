/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded derived adjunctions with an exact left adjoint

An exact left adjoint acts directly on unbounded derived categories.  For a Grothendieck-abelian
source of the right adjoint, the K-injective total right-derived owner supplies the right-hand
functor and its unit.  The only nonformal input is the absolute-derived pair condition required by
the general derived-adjunction theorem; the K-injective specialization installs that condition as
a named instance so callers do not rebuild proof-local `let` declarations.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe uC uD vC vD wC wD

namespace CategoryTheory.Adjunction.Derived.KInjective

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [Abelian C] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The exact left action on an unbounded derived category. -/
@[stacks 015F "exact left action on unbounded derived categories"]
noncomputable abbrev left (L : C ⥤ₑ D) :
    DerivedCategory C ⥤ DerivedCategory D :=
  L.obj.mapDerivedCategory

/-- The localization factor of the exact left action. -/
@[stacks 015F "exact left derived factor"]
noncomputable abbrev leftFactor (L : C ⥤ₑ D) :
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) ⋙ left L ⟶
      L.obj.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D) :=
  L.obj.mapDerivedCategoryFactors.hom

/-- Exact application to the cochain-level image agrees with termwise application of the
composite. -/
private def compositeCochainIso (L : C ⥤ₑ D) (R : D ⥤ C) [R.Additive] :
    (R.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙ left L ≅
      Functor.KInjectiveModel.ordinaryCochain (R ⋙ L.obj) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (R.mapHomologicalComplex (up ℤ))
      L.obj.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ L.obj)) (up ℤ))
      DerivedCategory.Q

end CategoryTheory.Adjunction.Derived.KInjective

end
