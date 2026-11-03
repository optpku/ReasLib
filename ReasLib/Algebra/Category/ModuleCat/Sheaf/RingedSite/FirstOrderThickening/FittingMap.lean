/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.RelativeDiagram
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials

/-!
# Fitting morphisms of a relative first-order thickening diagram

After identifying underlying topoi, a fitting map is a morphism of ring sheaves
`𝒪'₁ ⟶ 𝒪'₂` filling the omitted edge of a relative first-order thickening diagram,
compatibly with the given `g`-map of kernel ideals.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

set_option backward.privateInPublic true

open scoped SheafOfModules.RingedSite RelativeDerivation

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O1 O1' OB1 OB1' O2 O2' OB2 OB2' : Sheaf J CommRingCat.{w}}
variable {πO1 : O1' ⟶ O1} {πB1 : OB1' ⟶ OB1}
variable {πO2 : O2' ⟶ O2} {πB2 : OB2' ⟶ OB2}
variable [hπO1 : IsFirstOrderThickening πO1] [hπB1 : IsFirstOrderThickening πB1]
variable [hπO2 : IsFirstOrderThickening πO2] [hπB2 : IsFirstOrderThickening πB2]

namespace FittingMap

end FittingMap

end SheafOfModules.RingedSite.FirstOrderThickening
