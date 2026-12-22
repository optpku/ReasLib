/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Adjunction API for commutative-ring module-presheaf sheafification

This leaf packages the standard module-sheafification adjunction at the
canonical map from a commutative-ring presheaf to its sheafification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

universe u v w z

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [Presheaf.IsLocallyInjective J (sheafificationRingMap J 𝒪)]
variable [Presheaf.IsLocallySurjective J (sheafificationRingMap J 𝒪)]

/-- The right adjoint to module sheafification: forget a module sheaf and restrict scalars along
the canonical ring sheafification map. -/
noncomputable abbrev moduleSheafificationRightAdjoint :
    ringedSiteModuleCategory.{u, v, z, w} J (commRingSheafification J 𝒪) ⥤
      PresheafOfModules.{z} (ringPresheaf 𝒪) :=
  SheafOfModules.forget.{z} (Sheaf.ringSheafOfComm (commRingSheafification J 𝒪)) ⋙
    PresheafOfModules.restrictScalars.{z} (sheafificationRingMap J 𝒪)

/-- The canonical adjunction from module presheaves to module sheaves after sheafifying the
commutative structure presheaf. -/
noncomputable abbrev moduleSheafificationAdjunction :
    moduleSheafification J 𝒪 ⊣ moduleSheafificationRightAdjoint J 𝒪 :=
  PresheafOfModules.sheafificationAdjunction.{z} (sheafificationRingMap J 𝒪)

/-- The unit of the canonical module-sheafification adjunction. -/
noncomputable abbrev moduleSheafificationUnit :
    𝟭 (PresheafOfModules.{z} (ringPresheaf 𝒪)) ⟶
      moduleSheafification J 𝒪 ⋙ moduleSheafificationRightAdjoint J 𝒪 :=
  (moduleSheafificationAdjunction J 𝒪).unit

/-- The concrete counit natural transformation of the module-sheafification adjunction. -/
@[stacks 0G3Y "module sheafification adjunction counit"]
noncomputable abbrev moduleSheafificationCounit :
    moduleSheafificationRightAdjoint J 𝒪 ⋙ moduleSheafification J 𝒪 ⟶
      𝟭 (ringedSiteModuleCategory.{u, v, z, w} J (commRingSheafification J 𝒪)) :=
  (moduleSheafificationAdjunction J 𝒪).counit

/-- Forgetting the module structure after module sheafification agrees with sheafification of
the underlying additive presheaf. -/
noncomputable abbrev moduleSheafificationCompToSheaf :
    moduleSheafification J 𝒪 ⋙
        SheafOfModules.toSheaf.{z} (Sheaf.ringSheafOfComm (commRingSheafification J 𝒪)) ≅
      PresheafOfModules.toPresheaf.{z} (ringPresheaf 𝒪) ⋙
        presheafToSheaf J AddCommGrpCat.{z} :=
  PresheafOfModules.sheafificationCompToSheaf (sheafificationRingMap J 𝒪)

namespace ModuleSheafification

variable {𝒪₁ 𝒪₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (phi : 𝒪₁ ⟶ 𝒪₂)

end ModuleSheafification

end PresheafOfModules
