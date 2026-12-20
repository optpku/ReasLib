/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Construction
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Components

/-!
# Source-side comparison for a chosen pseudoinverse

Local full faithfulness lifts the chosen object equivalences and their
naturality data to an equivalence from the source-side composite to the
identity.
-/

@[expose] public section

universe wB vB uB wC vC uC

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace ChosenInverse

/-- The forward component at `X` of the source-side comparison. It is the
chosen local preimage of the forward object-equivalence morphism over
`F.obj X`. -/
noncomputable def leftApp (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    F.objPreimage (F.obj X) ⟶ X :=
  ((F.mapFunctor (F.objPreimage (F.obj X)) X).asEquivalence.inverse).obj
    (objPreimage.equivalence F (F.obj X)).hom

/-- The inverse component paired with `leftApp`. -/
noncomputable def leftInvApp (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    X ⟶ F.objPreimage (F.obj X) :=
  ((F.mapFunctor X (F.objPreimage (F.obj X))).asEquivalence.inverse).obj
    (objPreimage.equivalence F (F.obj X)).inv

/-- Mapping `leftApp` through `F` recovers the forward morphism of the chosen
object equivalence. -/
noncomputable def leftApp.mapIso (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    F.map (leftApp F X) ≅ (objPreimage.equivalence F (F.obj X)).hom :=
  let E := (F.mapFunctor (F.objPreimage (F.obj X)) X).asEquivalence
  E.counitIso.app (objPreimage.equivalence F (F.obj X)).hom

/-- Mapping `leftInvApp` through `F` recovers the inverse morphism of the
chosen object equivalence. -/
noncomputable def leftInvApp.mapIso (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    F.map (leftInvApp F X) ≅ (objPreimage.equivalence F (F.obj X)).inv :=
  let E := (F.mapFunctor X (F.objPreimage (F.obj X))).asEquivalence
  E.counitIso.app (objPreimage.equivalence F (F.obj X)).inv

/-- The image under `F` of the candidate unit for the source-side component
equivalence. -/
noncomputable def leftUnitImageIso (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    F.map (𝟙 (F.objPreimage (F.obj X))) ≅
      F.map (leftApp F X ≫ leftInvApp F X) :=
  F.mapId (F.objPreimage (F.obj X)) ≪≫
    (objPreimage.equivalence F (F.obj X)).unit ≪≫
    Bicategory.whiskerRightIso (leftApp.mapIso F X).symm
      (objPreimage.equivalence F (F.obj X)).inv ≪≫
    Bicategory.whiskerLeftIso (F.map (leftApp F X))
      (leftInvApp.mapIso F X).symm ≪≫
    (F.mapComp (leftApp F X) (leftInvApp F X)).symm

/-- The image under `F` of the counit for the source-side component
equivalence. -/
noncomputable def leftCounitImageIso (F : B ⥤ᵖ C) [F.IsBiequivalence] (X : B) :
    F.map (leftInvApp F X ≫ leftApp F X) ≅ F.map (𝟙 X) :=
  F.mapComp (leftInvApp F X) (leftApp F X) ≪≫
    Bicategory.whiskerRightIso (leftInvApp.mapIso F X)
      (F.map (leftApp F X)) ≪≫
    Bicategory.whiskerLeftIso
      (objPreimage.equivalence F (F.obj X)).inv
      (leftApp.mapIso F X) ≪≫
    (objPreimage.equivalence F (F.obj X)).counit ≪≫
    (F.mapId X).symm

end ChosenInverse

end CategoryTheory.Pseudofunctor
