/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction

/-!
# Change of rings for module sheafification

A morphism from a module presheaf to a restricted target presheaf descends canonically to a
morphism from its sheafification to the restriction of the target sheafification.  This is the
common adjunction layer used by sheaf-level base-change constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.ModuleSheafification

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O O' : Sheaf J CommRingCat.{w}}
variable (b : O ⟶ O')
variable {P : PresheafOfModules (Sheaf.ringSheafOfComm O).obj}
variable {Q : PresheafOfModules (Sheaf.ringSheafOfComm O').obj}

/-- A presheaf morphism into a restricted target descends to the corresponding morphism between
module sheafifications. -/
noncomputable def mapToRestriction
    (f : P ⟶ (PresheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap b).hom).obj Q) :
    (moduleSheafification O).obj P ⟶
      (restrictionAlong b).obj ((moduleSheafification O').obj Q) :=
  ((moduleSheafificationAdjunction O).homEquiv
    P ((restrictionAlong b).obj ((moduleSheafification O').obj Q))).symm
      (f ≫
        (PresheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap b).hom).map
          ((moduleSheafificationUnit O').app Q))

/-- Restrict a module presheaf before sheafifying it over the source ring sheaf. -/
abbrev restrictThenSheafify (b : O ⟶ O') :=
  PresheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap b).hom ⋙ moduleSheafification O

/-- Sheafify a module presheaf over the target ring sheaf and then restrict scalars. -/
abbrev sheafifyThenRestrict (b : O ⟶ O') :=
  moduleSheafification O' ⋙ restrictionAlong b

/-- The canonical adjunction comparison from sheafification after restriction to restriction
after sheafification. -/
noncomputable def restrictionComparison (b : O ⟶ O')
    (Q : PresheafOfModules (Sheaf.ringSheafOfComm O').obj) :
    (restrictThenSheafify b).obj Q ⟶ (sheafifyThenRestrict b).obj Q :=
  mapToRestriction b (𝟙 _)

section AdjunctionSpec

variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]

end AdjunctionSpec

end SheafOfModules.RingedSite.ModuleSheafification
