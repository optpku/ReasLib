/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings.Cochain
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-! # Tensor–Hom transport for Ext under change of rings -/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped DerivedExt

noncomputable section

universe u

namespace SheafOfModules.RingedSite.SameSite

-- Local instance justification (defeq pin): the total derived functor and module localization use the standard module derived category.

-- Local instance justification (defeq pin): the unbundled module category must use the same standard localization dictionary.

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R S : Sheaf J CommRingCat.{u}}

end SheafOfModules.RingedSite.SameSite
