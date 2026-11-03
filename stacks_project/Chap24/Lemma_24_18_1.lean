/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.DifferentialGraded.Module.Adjunction
import StacksCheckRecall

/-!
# Lemma 24.18.1

The differential graded module pullback-pushforward adjunction is owned by
`ReasLib.AlgebraicGeometry.RingedSite.DifferentialGraded.Module.Adjunction`.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.DGModule

variable {CX : Type uX} [Category.{vX} CX]
variable {CY : Type uY} [Category.{vY} CY]
variable {JX : GrothendieckTopology CX} {JY : GrothendieckTopology CY}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

/- Lemma 24.18.1 (0FRU): for `φ : f^*B ⟶ A`, morphisms `N ⟶ f_*M` of DG
`B`-modules correspond canonically to morphisms `f^*N ⟶ M` of DG `A`-modules. -/

end RingedSite.Hom.DGModule

end
