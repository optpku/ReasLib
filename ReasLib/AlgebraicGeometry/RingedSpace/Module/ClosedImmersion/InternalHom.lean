/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)

/-- The direct image of `𝒪_Z` as a commutative ring sheaf on `X`. -/
noncomputable abbrev pushedStructureSheaf :=
  (TopCat.Sheaf.pushforward CommRingCat i.hom.base).obj Z.sheaf

/-- Direct image before restriction of scalars along `𝒪_X ⟶ i_*𝒪_Z`. -/
noncomputable def pushforwardOverStructureSheaf :
    Z.Modules ⥤ SheafOfModules.RingedSite.ringedSiteModuleCategory
      (Opens.grothendieckTopology X) (pushedStructureSheaf i) :=
  SheafOfModules.pushforward
    (F := TopologicalSpace.Opens.map i.hom.base)
    (TopCat.Sheaf.ringSheafOfCommMap (𝟙 (pushedStructureSheaf i)))

/-- Restricting scalars after direct image over `i_*𝒪_Z` recovers module pushforward. -/
noncomputable def pushforwardFactorIso :
    pushforwardOverStructureSheaf i ⋙
        SheafOfModules.RingedSite.restrictionAlong.{u, u, u, u}
          (RingedSpace.Hom.commRingSheafPushforwardMap i) ≅
      RingedSpace.Hom.pushforward i :=
  SheafOfModules.pushforwardRestrictIso
    (F := TopologicalSpace.Opens.map i.hom.base)
    (R := Z.ringCatSheaf)
    (TopCat.Sheaf.ringSheafOfCommMap
      (RingedSpace.Hom.commRingSheafPushforwardMap i))
    (TopCat.Sheaf.ringSheafOfCommMap (𝟙 (pushedStructureSheaf i)))

end AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion
