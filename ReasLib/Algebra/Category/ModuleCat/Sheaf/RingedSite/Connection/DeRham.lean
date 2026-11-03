/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Homology.HomologicalComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Connection

/-! # De Rham complexes of integrable connections -/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace SheafOfModules.RingedSite.Connection

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {A O : Sheaf J CommRingCat.{max u v}} {φ : A ⟶ O}
variable {Ω F : ringedSiteModuleCategory J O}
variable {D : SheafOfModules.RelativeDerivation φ Ω}

end SheafOfModules.RingedSite.Connection
