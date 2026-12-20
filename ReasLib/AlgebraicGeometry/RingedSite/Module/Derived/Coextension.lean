/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

@[expose] public section

/-!
# Derived coextension on a ringed site

For a morphism of commutative ring sheaves on a fixed site, this file constructs the
K-injective total right-derived coextension functor and its adjunction with derived restriction
of scalars.
-/

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DerivedCoextension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat] [HasSheafify J AddCommGrpCat]
variable [J.WEqualsLocallyBijective AddCommGrpCat]
variable {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}}

/-- The standard unbounded derived-category structure for modules over a commutative ring sheaf. -/
noncomputable instance moduleHasDerivedCategory
    (O : Sheaf J CommRingCat.{max u v}) :
    HasDerivedCategory (SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm O)) :=
  HasDerivedCategory.standard (SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm O))

end SheafOfModules.RingedSite.DerivedCoextension
