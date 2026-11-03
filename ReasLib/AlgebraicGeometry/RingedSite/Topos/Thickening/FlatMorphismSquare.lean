/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Strict
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.FlatOver

/-!
# Flat morphism squares of first-order thickenings of ringed topoi

A commutative square of first-order thickenings over a morphism of ringed topoi carries
strict restriction squares, flat thickened vertical morphisms, and a relatively flat module.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe uC vC uB vB uC1 vC1 uC2 vC2 uB1 vB1 uB2 vB2 w

namespace RingedSite.ToposHom.Thickening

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
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC1.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC2.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB1.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JB2.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (forget RingCat.{w})]
variable [JB.HasSheafCompose (forget RingCat.{w})]
variable [JC1.HasSheafCompose (forget RingCat.{w})]
variable [JC2.HasSheafCompose (forget RingCat.{w})]
variable [JB1.HasSheafCompose (forget RingCat.{w})]
variable [JB2.HasSheafCompose (forget RingCat.{w})]
variable [JC.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JB.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JC1.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JC2.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JB1.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JB2.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC1 AddCommGrpCat.{w}]
variable [JC1.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify JC2 AddCommGrpCat.{w}]
variable [JC2.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify JB1 AddCommGrpCat.{w}]
variable [JB1.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify JB2 AddCommGrpCat.{w}]
variable [JB2.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O_B : Sheaf JB CommRingCat.{w}}
variable {O1' : Sheaf JC1 CommRingCat.{w}}
variable {O2' : Sheaf JC2 CommRingCat.{w}}
variable {OB1' : Sheaf JB1 CommRingCat.{w}}
variable {OB2' : Sheaf JB2 CommRingCat.{w}}

namespace FlatMorphismSquare

end FlatMorphismSquare

end RingedSite.ToposHom.Thickening
