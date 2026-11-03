/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.CanonicalMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {OB' O' O : Sheaf J CommRingCat.{max u v}}

namespace FlatLift

variable (π : O' ⟶ O) [hπ : IsFirstOrderThickening π]
variable [(restrictScalars (ringSheafMap π)).IsRightAdjoint]
variable (f' : OB' ⟶ O')
variable (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O)

variable {π f' F}

namespace Hom

end Hom

variable {OB : Sheaf J CommRingCat.{max u v}} {τ : OB' ⟶ OB}
variable [IsFirstOrderThickening τ]
variable {f : OB ⟶ O} [(restrictScalars (ringSheafMap f)).IsRightAdjoint]
variable (f') {hcomm : f' ≫ π = τ ≫ f}

end FlatLift

end SheafOfModules.RingedSite.FirstOrderThickening
