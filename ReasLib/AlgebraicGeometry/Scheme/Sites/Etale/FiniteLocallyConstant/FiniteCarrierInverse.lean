/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.ModuleSheafInverse
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Sites.Adjunction
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct

/-!
# Integer-module sheafification for finite locally constant sheaves

The equivalence between integer modules and abelian groups transports weak
sheafification from abelian presheaves to presheaves of integer modules.
The forgetful functors from integer modules to abelian groups and to types
preserve sheafification.

These instances accompany the small étale contexts for finite abelian
sheaves, linear frames, and sheaves of modules over a finite ring on a
connected scheme with a chosen geometric point.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme
noncomputable section
universe u v
namespace AlgebraicGeometry.Scheme.FiniteAbelianInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) AddCommGrpCat.{u + 1}]

end AlgebraicGeometry.Scheme.FiniteAbelianInverse

namespace AlgebraicGeometry.Scheme.LinearFrames
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable (R : Type v) [Ring R]

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]

end AlgebraicGeometry.Scheme.LinearFrames

namespace AlgebraicGeometry.Scheme.ModuleSheafInverse
variable {X : Scheme.{u}} [ConnectedSpace X]
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ] (xbar : GeometricPoint X)

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

end AlgebraicGeometry.Scheme.ModuleSheafInverse

namespace AlgebraicGeometry.Scheme.FiniteAbelianInverse
/-- Integer-module sheafification is transported through the native coefficient equivalence. -/
instance intModule_hasWeakSheafify {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] : HasWeakSheafify J (ModuleCat.{u + 1} ℤ) := by
  let F := forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}
  let E := F.asEquivalence
  letI : (sheafCompose J F).EssSurj :=
    { mem_essImage := fun A ↦
        ⟨(sheafCompose J E.inverse).obj A,
          ⟨ObjectProperty.isoMk _
            (Functor.isoWhiskerLeft A.obj E.counitIso)⟩⟩ }
  letI : (sheafCompose J F).Full := inferInstance
  letI : (sheafCompose J F).Faithful := inferInstance
  letI : (sheafCompose J F).IsEquivalence := { }
  let G := (CategoryTheory.Functor.whiskeringRight Cᵒᵖ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).obj F
  letI : G.IsEquivalence := inferInstance
  letI : (sheafToPresheaf J (ModuleCat.{u + 1} ℤ) ⋙ G).IsRightAdjoint :=
    inferInstanceAs ((sheafCompose J F ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1}).IsRightAdjoint)
  exact (Functor.isRightAdjoint_comp_iff_left (sheafToPresheaf J (ModuleCat.{u + 1} ℤ)) G).mp inferInstance
/-- Integer-module forgetfulness uses the native coefficient adjunction, then abelian forgetfulness. -/
instance intModule_forget_preservesSheafification {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) :
    J.PreservesSheafification (CategoryTheory.forget (ModuleCat.{u + 1} ℤ)) := by
  let F := forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}
  let G := CategoryTheory.forget AddCommGrpCat.{u + 1}
  let hF : J.PreservesSheafification F :=
    Sheaf.preservesSheafification_of_adjunction J F.asEquivalence.toAdjunction
  let hG : J.PreservesSheafification G := inferInstance
  refine ⟨?_⟩
  intro P Q f hf
  exact hG.le _ (hF.le _ hf)
instance intModule_forgetAb_preservesSheafification {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) :
    J.PreservesSheafification (forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}) :=
  Sheaf.preservesSheafification_of_adjunction J
    (forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).asEquivalence.toAdjunction
end AlgebraicGeometry.Scheme.FiniteAbelianInverse

namespace AlgebraicGeometry.Scheme.FiniteAbelianInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) AddCommGrpCat.{u + 1}]

end AlgebraicGeometry.Scheme.FiniteAbelianInverse
