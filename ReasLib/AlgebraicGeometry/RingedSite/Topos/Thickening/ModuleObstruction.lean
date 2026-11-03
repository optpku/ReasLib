/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.IdealHom
public import ReasLib.CategoryTheory.Sites.Topos.InternalCommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.ExistenceObstruction.Naturality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Same-site normalization and existence obstructions of ringed-topos thickenings -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite
open SheafOfModules.ChangeOfRings
open CategoryTheory.Abelian (Ext)

noncomputable section

set_option backward.privateInPublic true

universe uC vC uD vD uE vE w wExt

namespace RingedSite.ToposHom.Thickening

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (forget RingCat.{w})]
variable [JD.HasSheafCompose (forget RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O' : Sheaf JD CommRingCat.{w}}

variable [JC.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JD.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JD AddCommGrpCat.{w}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC CommRingCat.{w}]
variable [JC.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]

section Existence

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JC.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JD.HasSheafCompose (forget RingCat.{max uC vC})]
variable {O : Sheaf JC CommRingCat.{max uC vC}}
variable {O' : Sheaf JD CommRingCat.{max uC vC}}

variable [JC.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JD.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [HasSheafify JD AddCommGrpCat.{max uC vC}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable [HasWeakSheafify JC CommRingCat.{max uC vC}]
variable [JC.WEqualsLocallyBijective CommRingCat.{max uC vC}]
variable [HasWeakSheafify JC AddCommGrpCat.{max uC vC}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]

variable [HasSheafify JC AddCommGrpCat.{max uC vC}]

variable [HasFunctorialInjectives
  (ringedSiteModuleCategory.{uC, vC, max uC vC, max uC vC} JC O)]
variable [HasExt.{wExt} (ringedSiteModuleCategory.{uC, vC, max uC vC, max uC vC} JC O)]

end Existence

section Horizontal

variable {E : Type uE} [Category.{vE} E] {JE : GrothendieckTopology E}
variable [JE.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JE.HasSheafCompose (forget RingCat.{w})]
variable [JE.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JE AddCommGrpCat.{w}]
variable [JE.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O'' : Sheaf JE CommRingCat.{w}}

end Horizontal

end RingedSite.ToposHom.Thickening
