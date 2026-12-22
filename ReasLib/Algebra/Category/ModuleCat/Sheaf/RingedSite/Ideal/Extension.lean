/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal

/-!
# Extension of ideal sheaves

This module defines extension of an ideal subobject along a morphism of
commutative ring sheaves on a fixed site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.IdealSheaf

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [HasSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O O' : Sheaf J CommRingCat.{u}}

local instance sameSitePushforwardIsRightAdjoint (alpha : O ⟶ O') :
    (SheafOfModules.pushforward.{u} (F := 𝟭 C) (R := Sheaf.ringSheafOfComm O')
      (ringedSiteStructureMap alpha)).IsRightAdjoint := by
  let : (PresheafOfModules.pushforward.{u} (F := 𝟭 C) (R := (Sheaf.ringSheafOfComm O').obj)
      (ringedSiteStructureMap alpha).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 C) (R := (Sheaf.ringSheafOfComm O').obj)
        (ringedSiteStructureMap alpha).hom)
  exact (SheafOfModules.PullbackConstruction.adjunction.{u} (F := 𝟭 C) (R := Sheaf.ringSheafOfComm O')
    (ringedSiteStructureMap alpha)).isRightAdjoint

/-- The canonical map whose image is the extension of an ideal sheaf along a morphism of
commutative ring sheaves on the same site. -/
noncomputable def extensionMap (I : Subobject (unitModule J O)) (alpha : O ⟶ O') :
    (SheafOfModules.pullback.{u} (F := 𝟭 C) (R := Sheaf.ringSheafOfComm O')
      (ringedSiteStructureMap alpha)).obj
        (I : ringedSiteModuleCategory J O) ⟶ unitModule J O' :=
  (SheafOfModules.pullback.{u} (F := 𝟭 C) (R := Sheaf.ringSheafOfComm O')
    (ringedSiteStructureMap alpha)).map I.arrow ≫
    SheafOfModules.pullbackObjUnitToUnit (F := 𝟭 C) (R := Sheaf.ringSheafOfComm O')
      (ringedSiteStructureMap alpha)

/-- The extension `I O'` of an ideal sheaf along a morphism `O ⟶ O'`, defined as the image
of the scalar-extended ideal inclusion in the structure module of `O'`. -/
noncomputable def extension (I : Subobject (unitModule J O)) (alpha : O ⟶ O') :
    Subobject (unitModule J O') :=
  imageSubobject (extensionMap I alpha)

end SheafOfModules.RingedSite.IdealSheaf
