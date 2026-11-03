/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.LocalizationAway
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Single
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.ProjectionFormula
public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated.Equiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# Iterating localization-away derived internal Hom

@stack 0A6C

The projection formula identifies the derived tensor of the degree-zero principal localizations
at `f` and `g` with the degree-zero localization at `f * g`.  Currying then identifies iterated
localization-away internal Hom with localization away from the product.

The selected closed structure and fixed-right tensor model remain explicit: neither is canonical
from the ambient derived category alone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.DerivedCategory.DerivedTensor _root_.DerivedInternalHom

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.LocalizationAway

variable {A : Type u} [CommRing A]

/-- The additive comparison between the restricted regular `A_f`-module and `A_f` as an
`A`-module. -/
@[stacks 0A6C "restricted regular localization additive comparison"]
noncomputable def restrictedRegularAddIso (f : A) :
    (forget₂ (ModuleCat A) Ab).obj
        (CategoryTheory.ModuleCat.restrictedRegular
          (algebraMap A (Localization.Away f))) ≅
      (forget₂ (ModuleCat A) Ab).obj
        (ModuleCat.of A (Localization.Away f)) :=
  (CategoryTheory.ModuleCat.RestrictScalars.regularEquiv
    (A := A) (B := Localization.Away f)).toAddEquiv.toAddCommGrpIso

/-- The restricted regular localization comparison respects the `A`-action. -/
@[stacks 0A6C "restricted regular localization scalar compatibility"]
theorem restrictedRegularAddIso_smul (f r : A) :
    (restrictedRegularAddIso f).hom ≫
        (ModuleCat.of A (Localization.Away f)).smul r =
      (CategoryTheory.ModuleCat.restrictedRegular
        (algebraMap A (Localization.Away f))).smul r ≫
        (restrictedRegularAddIso f).hom := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hφ (y : CategoryTheory.ModuleCat.restrictedRegular
      (algebraMap A (Localization.Away f))) :
      (ConcreteCategory.hom (restrictedRegularAddIso f).hom) y =
        CategoryTheory.ModuleCat.RestrictScalars.regularEquiv
          (A := A) (B := Localization.Away f) y := rfl
  have ht (y : Localization.Away f) :
      (ConcreteCategory.hom
        ((ModuleCat.of A (Localization.Away f)).smul r)) y = r • y := rfl
  have hs (y : CategoryTheory.ModuleCat.restrictedRegular
      (algebraMap A (Localization.Away f))) :
      (ConcreteCategory.hom
        ((CategoryTheory.ModuleCat.restrictedRegular
          (algebraMap A (Localization.Away f))).smul r)) y = r • y := rfl
  rw [hφ, ht, hs, hφ]
  exact (CategoryTheory.ModuleCat.RestrictScalars.regularEquiv
    (A := A) (B := Localization.Away f)).map_smul r
      (show CategoryTheory.ModuleCat.restrictedRegular
        (algebraMap A (Localization.Away f)) from x) |>.symm

/-- The restricted regular `A_f`-module is canonically the localization `A_f` as an
`A`-module. -/
@[stacks 0A6C "restricted regular principal-localization module comparison"]
noncomputable def restrictedRegularIso (f : A) :
    CategoryTheory.ModuleCat.restrictedRegular
        (algebraMap A (Localization.Away f)) ≅
      ModuleCat.of A (Localization.Away f) :=
  ModuleCat.isoMk (restrictedRegularAddIso f) (restrictedRegularAddIso_smul f)

/-- Degree-zero embedding of the restricted regular principal-localization comparison. -/
@[stacks 0A6C "restricted regular principal-localization single comparison"]
noncomputable def restrictedRegularSingleIso (f : A) :
    CategoryTheory.ModuleCat.restrictedRegular₀
        (algebraMap A (Localization.Away f)) ≅
      ModuleCat.single0 (ModuleCat.of A (Localization.Away f)) :=
  (DerivedCategory.singleFunctor (ModuleCat A) (0 : ℤ)).mapIso
    (restrictedRegularIso f)

end CategoryTheory.ModuleCat.LocalizationAway

namespace CategoryTheory.DerivedCategory.LocalizationAway

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalizationAway

namespace CategoryTheory.DerivedCategory

section Closed

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

end Closed

end CategoryTheory.DerivedCategory
