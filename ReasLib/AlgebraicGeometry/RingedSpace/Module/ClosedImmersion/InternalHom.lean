/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward

/-!
# Factoring pushforward of modules on ringed spaces

For a morphism of ringed spaces `i : Z ⟶ X`, a sheaf of `𝒪_Z`-modules first pushes
forward to a sheaf of modules over the direct image ring sheaf `i_*𝒪_Z` on `X`.
Restriction of scalars along the structure map `𝒪_X ⟶ i_*𝒪_Z` then gives a sheaf
of `𝒪_X`-modules. The natural isomorphism `pushforwardFactorIso` identifies this
composite with the usual module pushforward along `i`. This factorization applies
to arbitrary morphisms of ringed spaces, including closed immersions.
-/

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
