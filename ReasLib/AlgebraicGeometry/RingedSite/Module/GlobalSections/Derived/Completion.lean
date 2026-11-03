/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completion.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExtendedCech
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Derived completion and sections over an object of a ringed site

For a finite-type ideal sheaf generated over an object by a finite family, derived sections
of a completion are the derived completion of sections at the ideal spanned by that family.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory
open Opposite
open RingedSite.Hom
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.ExtendedCech

noncomputable section

universe u

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}

end RingedSite.Hom.ModuleDerived
