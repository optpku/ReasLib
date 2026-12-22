/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module pullback from a continuous presentation

A continuous functor of sites together with an inverse-image-form structure-ring map determines
direct and inverse image functors on sheaves of modules.  This presentation layer does not impose
the representable-flatness hypothesis carried by `RingedSite.Hom`.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe uX vX uY vY w z

namespace SheafOfModules.RingedSite

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable (F : C ⥤ D) [F.IsContinuous JX JY]
variable (φ : OX ⟶ (F.sheafPushforwardContinuous CommRingCat.{w} JX JY).obj OY)

/-- The underlying morphism of ring sheaves associated to a continuous commutative-ringed
presentation. -/
@[stacks 03D6 "continuous presentation"]
def moduleStructureMap :
    Sheaf.ringSheafOfComm OX ⟶
      (F.sheafPushforwardContinuous RingCat.{w} JX JY).obj (Sheaf.ringSheafOfComm OY) :=
  (sheafCompose JX (forget₂ CommRingCat.{w} RingCat.{w})).map φ

/-- Direct image of module sheaves associated to a continuous presentation. -/
@[stacks 03D6 "(1), continuous presentation"]
noncomputable abbrev modulePushforward :
    ringedSiteModuleCategory.{uY, vY, z, w} JY OY ⥤
      ringedSiteModuleCategory.{uX, vX, z, w} JX OX :=
  SheafOfModules.pushforward.{z} (moduleStructureMap F φ)

/-- Inverse image of module sheaves associated to a continuous presentation. -/
@[stacks 03D6 "(2), continuous presentation"]
noncomputable abbrev modulePullback
    [(SheafOfModules.pushforward.{z} (moduleStructureMap F φ)).IsRightAdjoint] :
    ringedSiteModuleCategory.{uX, vX, z, w} JX OX ⥤
      ringedSiteModuleCategory.{uY, vY, z, w} JY OY :=
  SheafOfModules.pullback.{z} (moduleStructureMap F φ)

namespace modulePullbackComplex

end modulePullbackComplex
end SheafOfModules.RingedSite
