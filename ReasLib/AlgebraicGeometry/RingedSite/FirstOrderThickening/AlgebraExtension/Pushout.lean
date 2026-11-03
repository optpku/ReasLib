/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRing.Sheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Split

/-! # Coefficient pushout of square-zero algebra extensions -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.CommRing
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TrivSqZeroExt

noncomputable section
set_option backward.privateInPublic true
set_option maxHeartbeats 1600000

universe u

namespace SheafOfModules.RingedSite.FirstOrderThickening.Solution

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {A B : Sheaf J CommRingCat.{u}} {f : A ⟶ B}
variable {F H : SheafOfModules (ringSheaf J B)}
variable (c : F ⟶ H)

namespace Pushout

end Pushout

end SheafOfModules.RingedSite.FirstOrderThickening.Solution
