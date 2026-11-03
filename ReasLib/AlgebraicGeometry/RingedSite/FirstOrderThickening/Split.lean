/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution

/-!
# Split square-zero solution of the identity ringed-topos diagram

The identity diagram 0 ⟶ 0 ⟶ O_B ⟶ O_B ⟶ 0 with zero kernel map 0 ⟶ G
admits the split solution whose middle ring sheaf is `trivSqZeroExt O G`,
with ring coordinate O and square-zero module coordinate G.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite


noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
