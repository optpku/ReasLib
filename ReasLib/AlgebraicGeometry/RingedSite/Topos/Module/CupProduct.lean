/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear

/-! # Degree-zero cup products for modules on commutative ringed topoi -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite (ringSheaf ringedSiteModuleCategory
    moduleSheafificationHomEquiv)

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom.ModulePushforward

variable {C_X : Type uX} [Category.{vX} C_X]
variable {C_Y : Type uY} [Category.{vY} C_Y]
variable {J_X : GrothendieckTopology C_X} {J_Y : GrothendieckTopology C_Y}
variable [J_X.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J_Y.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J_X.HasSheafCompose (forget RingCat.{w})]
variable [J_Y.HasSheafCompose (forget RingCat.{w})]
variable [HasWeakSheafify J_X AddCommGrpCat.{w}]
variable [J_X.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J_Y AddCommGrpCat.{w}]
variable [J_Y.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O_X : Sheaf J_X CommRingCat.{w}} {O_Y : Sheaf J_Y CommRingCat.{w}}

end RingedSite.ToposHom.ModulePushforward
