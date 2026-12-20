/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

@[expose] public section

/-!
# Composition of Bounded-Below Right Derived Functors

This module specializes the arbitrary-localization comparison to Mathlib's bounded-below derived
categories.  Its main transformation is literally a natural transformation of functors
`D⁺(A) ⥤ D⁺(C)`:

`R(F ⋙ G) ⟶ RF ⋙ RG`.

The comparison data and factorization require only the three relevant total right derived
functors.  Under enough injectives, Mathlib supplies those instances automatically.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped CategoryTheory

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Composition.BoundedBelow

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C]
variable (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

/-- Bridge the canonical bounded-below right-derived-functor input to the unfolded homotopy
functor expression used by the localization implementation.  Keeping this one-way instance in
the shared owner prevents implementation-level `mapHomotopyCategoryPlus` parameters from leaking
into downstream APIs. -/
noncomputable instance canonicalHasRightDerivedFunctor
    (F : A ⥤ B)
    [F.Additive]
    [h : F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    (F.mapHomotopyCategoryPlus ⋙
      (DerivedCategory.Plus.Qh : HomotopyCategory.Plus B ⥤ DerivedCategory.Plus B)).HasRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso A) := h

section SourceIso

variable {H : A ⥤ C} [H.Additive]
variable [H.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [(F ⋙ G).toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]

/-- An underived isomorphism `H ≅ F ⋙ G` canonically identifies the bounded-below total
right-derived functor of `H` with that of `F ⋙ G`. -/
@[stacks 05T4 "bounded-below right-derived source comparison from an underived isomorphism"]
noncomputable def sourceIsoOfIso (hcomp : H ≅ F ⋙ G) :
    H.toBoundedBelowDerived.totalRightDerived
        (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
        (HomotopyCategory.Plus.quasiIso A) ≅
      (F ⋙ G).toBoundedBelowDerived.totalRightDerived
        (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
        (HomotopyCategory.Plus.quasiIso A) :=
  RightDerived.mapNatIso
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A)
    (toBoundedBelowDerived.compIsoOfIso F G hcomp ≪≫
      (toBoundedBelowDerived.compIso F G).symm)

end SourceIso

section Comparison
variable [F.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [(F ⋙ G).toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [G.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso B)]

/-- The canonical comparison `R(F ⋙ G) ⟶ RF ⋙ RG` between functors
`D⁺(A) ⥤ D⁺(C)`. -/
@[stacks 015M "bounded-below right-derived composition comparison"]
noncomputable def comparison :
    Functor.RightDerived.Bounded.functor (F ⋙ G) ⟶
      Functor.RightDerived.Bounded.functor F ⋙
        Functor.RightDerived.Bounded.functor G :=
  RightDerived.Composition.Localization.comparison
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus B ⥤ DerivedCategory.Plus B) F G

/-- The comparison `RH ⟶ RF ⋙ RG` obtained from an underived identification
`H ≅ F ⋙ G`. -/
@[stacks 015M "bounded-below right-derived composition comparison from an underived isomorphism"]
noncomputable def comparisonOfIso
    {H : A ⥤ C} [H.Additive]
    [H.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (hcomp : H ≅ F ⋙ G) :
    H.toBoundedBelowDerived.totalRightDerived
        (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
        (HomotopyCategory.Plus.quasiIso A) ⟶
      (F.mapHomotopyCategoryPlus ⋙
          (DerivedCategory.Plus.Qh : HomotopyCategory.Plus B ⥤ DerivedCategory.Plus B)).totalRightDerived
            (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
            (HomotopyCategory.Plus.quasiIso A) ⋙
        G.toBoundedBelowDerived.totalRightDerived
          (DerivedCategory.Plus.Qh : HomotopyCategory.Plus B ⥤ DerivedCategory.Plus B)
          (HomotopyCategory.Plus.quasiIso B) :=
  (sourceIsoOfIso F G hcomp).hom ≫ comparison F G

end Comparison

namespace Comparison

end Comparison

end CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
