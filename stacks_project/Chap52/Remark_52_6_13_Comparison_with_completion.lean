/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completion.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf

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

/- Remark 52.6.13 (Comparison with completion): the derived quotient tensor stages. -/

/- Remark 52.6.13 (Comparison with completion): the quotient tensor transitions. -/

/- Remark 52.6.13 (Comparison with completion): completionQuotientStage_isDerivedComplete. -/

/- Remark 52.6.13 (Comparison with completion): completionQuotientFactor_fac. -/

/- Remark 52.6.13 (Comparison with completion): completionQuotientMap_factor_unique. -/

/- Remark 52.6.13 (Comparison with completion): completionQuotientMap_factor_compatible. -/

/- Remark 52.6.13 (Comparison with completion) -/

end RingedSite.Hom.ModuleDerived
