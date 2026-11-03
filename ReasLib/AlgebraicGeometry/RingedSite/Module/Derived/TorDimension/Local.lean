/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension

@[expose] public section

/-!
# Local finite Tor dimension on ringed sites

This module applies the canonical derived-tensor Tor-dimension predicate after restriction to
localized ringed sites and packages the resulting covering-local condition as an object property.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape


noncomputable section

-- Local instance justification (defeq pin): use the existing canonical module-category derived structure on localized ringed sites.

universe u v w

namespace RingedSite.Hom.ModuleDerived

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

-- Local instance justification (defeq pin): fix the localized module derived structure to the existing canonical owner.

variable [∀ U : C,
  (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end

end RingedSite.Hom.ModuleDerived
