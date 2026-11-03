/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.FlatMorphismSquare.Obstruction
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Abelian (Ext)
open SheafOfModules.RingedSite

noncomputable section

universe uC vC uB vB uC1 vC1 uC2 vC2 uB1 vB1 uB2 vB2 wExt

open RingedSite RingedSite.ToposHom RingedSite.ToposHom.Thickening
open RingedSite.ToposHom.Thickening.FlatMorphismSquare

variable {C : Type uC} [Category.{vC} C]
variable {B : Type uB} [Category.{vB} B]
variable {C1 : Type uC1} [Category.{vC1} C1]
variable {C2 : Type uC2} [Category.{vC2} C2]
variable {B1 : Type uB1} [Category.{vB1} B1]
variable {B2 : Type uB2} [Category.{vB2} B2]
variable {JC : GrothendieckTopology C}
variable {JB : GrothendieckTopology B}
variable {JC1 : GrothendieckTopology C1}
variable {JC2 : GrothendieckTopology C2}
variable {JB1 : GrothendieckTopology B1}
variable {JB2 : GrothendieckTopology B2}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JB.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JC1.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JC2.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JB1.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JB2.HasSheafCompose (forget₂ CommRingCat.{max uC vC} RingCat.{max uC vC})]
variable [JC.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JB.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JC1.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JC2.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JB1.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JB2.HasSheafCompose (forget RingCat.{max uC vC})]
variable [JC.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JB.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JC1.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JC2.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JB1.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [JB2.HasSheafCompose (forget₂ RingCat.{max uC vC} AddCommGrpCat.{max uC vC})]
variable [HasSheafify JC1 AddCommGrpCat.{max uC vC}]
variable [JC1.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable [HasSheafify JC2 AddCommGrpCat.{max uC vC}]
variable [JC2.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable [HasSheafify JB1 AddCommGrpCat.{max uC vC}]
variable [JB1.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable [HasSheafify JB2 AddCommGrpCat.{max uC vC}]
variable [JB2.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable [HasWeakSheafify JC AddCommGrpCat.{max uC vC}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{max uC vC}]
variable {O : Sheaf JC CommRingCat.{max uC vC}}
variable {O_B : Sheaf JB CommRingCat.{max uC vC}}
variable {O1' : Sheaf JC1 CommRingCat.{max uC vC}}
variable {O2' : Sheaf JC2 CommRingCat.{max uC vC}}
variable {OB1' : Sheaf JB1 CommRingCat.{max uC vC}}
variable {OB2' : Sheaf JB2 CommRingCat.{max uC vC}}

/- Lemma 91.12.3: in a coherent square of strict flat morphisms of first-order
thickenings, the canonical coefficient map sends the identity-infinitesimal
existence obstruction for the second thickening to that for the first. -/

