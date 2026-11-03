/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.FirstOrderThickening.IsoClass
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.NaiveCotangent.Functoriality

/-!
# Geometric Ext fibres of first-order deformation solutions

The cotangent comparison classifies solutions with a prescribed map on kernels by the
fibre over the pullback-and-coefficient image of the tautological extension class.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf.InternalCommRing
open SheafOfModules.RingedSite
open RingedSite.ToposHom

open scoped DerivedExt RingedSite.ToposHom

noncomputable section

universe u

namespace RingedSite.FirstOrderThickening.Solution

-- Local instance justification (defeq pin): the geometric Ext comparison and extension classification must use the same standard module derived category.

-- Local instance justification (defeq pin): the commutative-sheaf presentation selects that same standard localization.

variable {B : Type u} [Category.{u} B] {JB : GrothendieckTopology B}
variable [JB.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JB.HasSheafCompose (forget RingCat.{u})]
variable [JB.HasSheafCompose (forget CommRingCat.{u})]
variable [JB.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify JB CommRingCat.{u}] [JB.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasSheafify JB AddCommGrpCat.{u}] [JB.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {OB OB' : Sheaf JB CommRingCat.{u}}
variable {C : Type u} [Category.{u} C] {JC : GrothendieckTopology C}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JC.HasSheafCompose (forget RingCat.{u})]
variable [JC.HasSheafCompose (forget CommRingCat.{u})]
variable [JC.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify JC CommRingCat.{u}] [JC.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasSheafify JC AddCommGrpCat.{u}] [JC.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O : Sheaf JC CommRingCat.{u}}

variable (t : OB' ⟶ OB) [IsFirstOrderThickening t]

variable (G : SheafOfModules.{u} (ringSheaf JC O))

end RingedSite.FirstOrderThickening.Solution
