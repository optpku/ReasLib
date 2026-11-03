/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Cohomology
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total hypercovering Čech complexes

This leaf assembles the integer-indexed row, double complex, and total complex of a
fixed-target hypercovering Čech construction, together with the singleton weakly
contractible hypothesis used to identify `RΓ(U, E)` with `Tot(s(ℰ(K)))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex HomologicalComplex₂
open DerivedCategory.Plus (Q)
open Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C} {U : C}

namespace IsWeaklyContractibleSingleton

end IsWeaklyContractibleSingleton

end CategoryTheory.Hypercovering

namespace CategoryTheory.Hypercovering.Cech

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {U : C}

/-- Sheaves of abelian groups valued in the hypercovering coefficient universe form an abelian
category. -/
instance sheafAddCommGrp_abelian :
    Abelian (Sheaf J AddCommGrpCat.{max w v}) :=
  sheafIsAbelian

/-- Bounded-below derived sections `RΓ(U, -)`, viewed in `D(Ab)` at the sheaf coefficient
universe. -/
noncomputable abbrev derivedSections (J : GrothendieckTopology C) (U : C)
    [HasSheafify J AddCommGrpCat.{max w v}]
    [Functor.HasRightDerivedFunctor
      ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v}))] :
    DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
      DerivedCategory AddCommGrpCat.{max w v} :=
  Functor.totalRightDerived
    ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
    DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v})) ⋙
  DerivedCategory.Plus.ι

/-- Bounded-below derived sections after the coefficient universe lift used by
`complexInCoefficients`. -/
noncomputable abbrev derivedSectionsUlift (J : GrothendieckTopology C) (U : C)
    [HasSheafify J AddCommGrpCat.{max w v}]
    [Functor.HasRightDerivedFunctor
      ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v}))] :
    DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) ⥤
      DerivedCategory AddCommGrpCat.{max u v w} :=
  derivedSections J U ⋙ (AddCommGrpCat.uliftFunctor.{u, max w v}).mapDerivedCategory

variable [DecidableEq ℤ]
variable [∀ (L : HomologicalComplex₂ AddCommGrpCat.{max u v w} (up ℤ) (up ℤ)),
  L.HasTotal (up ℤ)]

end CategoryTheory.Hypercovering.Cech

end
