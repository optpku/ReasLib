/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheafification of commutative-ring module presheaves

This leaf owns the comparison between sheafification before and after forgetting
commutativity, together with the induced module-sheafification functor.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

universe u v w z

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]

/-- The commutative-ring-valued sheafification of a presheaf of commutative rings. -/
abbrev commRingSheafification (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) :
    Sheaf J CommRingCat.{w} :=
  (presheafToSheaf J CommRingCat.{w}).obj 𝒪

/-- The map on commutative ring sheafifications induced by a presheaf morphism. -/
abbrev commRingSheafificationMap {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{w}}
    (α : 𝒪 ⟶ 𝒪') :
    commRingSheafification J 𝒪 ⟶ commRingSheafification J 𝒪' :=
  (presheafToSheaf J CommRingCat.{w}).map α

/-- The canonical ring map from a commutative-ring-valued presheaf to the underlying ring
presheaf of its sheafification. -/
abbrev sheafificationRingMap (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) :
    ringPresheaf 𝒪 ⟶ (Sheaf.ringSheafOfComm (commRingSheafification J 𝒪)).obj :=
  presheafStructureMap (CategoryTheory.toSheafify J 𝒪)

/-- Sheafification of presheaves of modules along the canonical map from a commutative-ring
presheaf to its sheafification.

The local injectivity and surjectivity witnesses are explicit inferable inputs so the functor's
computational data does not capture a particular proof implementation. -/
abbrev moduleSheafification (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [Presheaf.IsLocallyInjective J (sheafificationRingMap J 𝒪)]
    [Presheaf.IsLocallySurjective J (sheafificationRingMap J 𝒪)] :
    PresheafOfModules.{z} (ringPresheaf 𝒪) ⥤
      ringedSiteModuleCategory.{u, v, z, w} J (commRingSheafification J 𝒪) :=
  PresheafOfModules.sheafification.{z} (sheafificationRingMap J 𝒪)

end PresheafOfModules
