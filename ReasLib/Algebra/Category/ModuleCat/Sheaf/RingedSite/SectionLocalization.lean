/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization

/-!
# Localization of module sheaves on a ringed site

For a compatible family of local sections of a commutative ring sheaf, localization of module
sheaves is the canonical same-site pullback along the localization of the coefficient sheaf.
The resulting adjunction gives its reusable universal property, while a natural isomorphism
identifies this model with extension of scalars.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Presheaf

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.SectionLocalization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {O : Sheaf J CommRingCat.{max u v}}
variable (S : SubmonoidPresheaf O.obj)

/-- The localization map of ring sheaves, in the identity-site form expected by module
pullback. -/
@[stacks 01D1 "localized coefficient sheaf map",
  stacks 0EMD "localized coefficient sheaf map"]
noncomputable abbrev structureMap :
    Sheaf.ringSheafOfComm O ⟶
      ((𝟭 C).sheafPushforwardContinuous RingCat.{max u v} J J).obj
        (Sheaf.ringSheafOfComm S.localizationSheaf) :=
  ringedSiteStructureMap S.toLocalizationSheaf

variable [(SheafOfModules.pushforward (structureMap S)).IsRightAdjoint]

/-- Lemma 17.27.2 (01D1) (2) and Lemma 18.44.2 (0EMD): the functor localizing
module sheaves along the chosen sections. -/
@[stacks 01D1 "localization functor for module sheaves",
  stacks 0EMD "localization functor for module sheaves"]
noncomputable def functor :
    ringedSiteModuleCategory J O ⥤ ringedSiteModuleCategory J S.localizationSheaf :=
  SheafOfModules.pullback (structureMap S)

/-- The localized module sheaf associated to a module sheaf over the original ring sheaf. -/
noncomputable abbrev obj (F : ringedSiteModuleCategory J O) :
    ringedSiteModuleCategory J S.localizationSheaf :=
  (functor S).obj F

/-- Pullback along the localization map is left adjoint to restriction of scalars. -/
@[stacks 0EMD "localization and restriction adjunction"]
noncomputable def adjunction :
    functor S ⊣ restrictionAlong S.toLocalizationSheaf :=
  (SheafOfModules.pullbackPushforwardAdjunction (structureMap S)).ofNatIsoRight
    (SheafOfModules.ChangeOfRings.pushforwardIso
      (Sheaf.ringSheafOfCommMap S.toLocalizationSheaf))

/-- Restriction of scalars along the localization morphism is canonically a right adjoint. -/
noncomputable instance restrictionIsRightAdjoint :
    (restrictionAlong S.toLocalizationSheaf).IsRightAdjoint :=
  (adjunction S).isRightAdjoint

/-- The canonical map from a module sheaf to the restriction of its localization. -/
noncomputable def unit (F : ringedSiteModuleCategory J O) :
    F ⟶ (restrictionAlong S.toLocalizationSheaf).obj (obj S F) :=
  (adjunction S).unit.app F

/-- The Hom equivalence characterizing localization of module sheaves. -/
noncomputable def homEquiv (F : ringedSiteModuleCategory J O)
    (G : ringedSiteModuleCategory J S.localizationSheaf) :
    (obj S F ⟶ G) ≃
      (F ⟶ (restrictionAlong S.toLocalizationSheaf).obj G) :=
  (adjunction S).homEquiv F G

/-- The explicit adjoint transpose of a map into the restriction of a localized-ring
module. -/
noncomputable def lift {F : ringedSiteModuleCategory J O}
    {G : ringedSiteModuleCategory J S.localizationSheaf}
    (f : F ⟶ (restrictionAlong S.toLocalizationSheaf).obj G) :
    obj S F ⟶ G :=
  (homEquiv S F G).symm f

/-- Lemma 17.27.2 (01D1) (2) and Lemma 18.44.2 (0EMD) (2): localization of
module sheaves is canonically extension of scalars along the localized coefficient sheaf,
the categorical form of `S⁻¹O ⊗_O F`. -/
@[stacks 01D1 "sheafified localized modules as extension of scalars",
  stacks 0EMD "localized modules as extension of scalars"]
noncomputable def extensionIso :
    functor S ≅ SheafOfModules.ChangeOfRings.extendScalars
      (Sheaf.ringSheafOfCommMap S.toLocalizationSheaf) :=
  SheafOfModules.ChangeOfRings.extendScalarsIso
    (Sheaf.ringSheafOfCommMap S.toLocalizationSheaf) (adjunction S)

/-- The forward pointwise comparison from sheaf localization to extension of scalars. -/
@[stacks 01D1 "localized module comparison to extension of scalars",
  stacks 0EMD "localized module comparison to extension of scalars"]
noncomputable def extensionHom (F : ringedSiteModuleCategory J O) :
    obj S F ⟶
      (SheafOfModules.ChangeOfRings.extendScalars
        (Sheaf.ringSheafOfCommMap S.toLocalizationSheaf)).obj F :=
  (extensionIso S).hom.app F

/-- The inverse pointwise comparison from extension of scalars to sheaf localization. -/
@[stacks 01D1 "inverse localized module comparison to extension of scalars",
  stacks 0EMD "inverse localized module comparison to extension of scalars"]
noncomputable def extensionInv (F : ringedSiteModuleCategory J O) :
    (SheafOfModules.ChangeOfRings.extendScalars
        (Sheaf.ringSheafOfCommMap S.toLocalizationSheaf)).obj F ⟶ obj S F :=
  (extensionIso S).inv.app F

-- These constructions use only the canonical localization map, the selected adjoint supplied by
-- `IsRightAdjoint`, and the existing change-of-rings comparison. Any inherited `sorryAx` is in
-- proof fields of the localization presheaf and its natural transformations.

end SheafOfModules.RingedSite.SectionLocalization
