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
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.Functor.Derived.Cochain
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Cochain comparisons for derived adjunctions with an exact left functor

Let `L : C ⥤ D` be exact and let `R : D ⥤ C` be additive with a total right
derived functor. On cochain complexes over `C`, `leftRightFactor` compares
applying the derived functor of `L` after localization with applying `L`
degreewise before localization, then applies the total right derived functor
of `R` to that comparison. On cochain complexes over `D`, `rightLeftUnit`
postcomposes the cochain right-derived unit of `R` with the derived functor of `L`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe uC uD vC vD wC wD

namespace CategoryTheory.Adjunction.Derived.ExactLeft

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (L : C ⥤ₑ D) (R : D ⥤ C) [R.Additive]
variable [(Functor.Homotopy.toDerived R).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso D (up ℤ))]

/-- The exact localization comparison postcomposed with a total right derived functor. -/
abbrev leftRightFactor :
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) ⋙
        (L.obj.mapDerivedCategory ⋙ Functor.RightDerived.Homotopy.functor R) ⟶
      (L.obj.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D)) ⋙
          Functor.RightDerived.Homotopy.functor R :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight L.obj.mapDerivedCategoryFactors.hom
      (Functor.RightDerived.Homotopy.functor R)

/-- The cochain right-derived unit postcomposed with an exact derived functor. -/
abbrev rightLeftUnit :
    (R.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)) ⋙
          L.obj.mapDerivedCategory ⟶
      (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D) ⋙
        (Functor.RightDerived.Homotopy.functor R ⋙ L.obj.mapDerivedCategory) :=
  Functor.whiskerRight (Functor.RightDerived.Homotopy.cochainUnit R)
      L.obj.mapDerivedCategory ≫ (Functor.associator _ _ _).hom

end CategoryTheory.Adjunction.Derived.ExactLeft
