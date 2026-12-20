/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-! # Restriction of derived global sections along a functor of sites -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace CategoryTheory.Sheaf

private instance opensLocallySmall (Y : Type uC) [TopologicalSpace Y] :
    LocallySmall.{uC + 1} (TopologicalSpace.Opens Y) :=
  ⟨fun U V => @Small.trans_univLE.{uC, uC + 1, uC} (U ⟶ V) inferInstance inferInstance⟩

private instance opensSmallModelLimits (Y : Type uC) [TopologicalSpace Y]
    (V : (TopologicalSpace.Opens Y)ᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow V (equivSmallModel.{uC + 1} (TopologicalSpace.Opens Y)).inverse.op)
      AddCommGrpCat.{uC + 1} :=
  HasLimitsOfShape.of_small _ _

private theorem opensGrothendieckProof (Y : Type uC) [TopologicalSpace Y]
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{uC + 1}] :
    IsGrothendieckAbelian.{uC + 1}
      (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{uC + 1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{uC + 1}
    (Opens.grothendieckTopology Y) AddCommGrpCat.{uC + 1}

set_option backward.privateInPublic true in
/-- Abelian sheaves on the open-set site of a topological space form a
Grothendieck abelian category when coefficients lie in the next universe. -/
instance opensGrothendieckLargerCoefficients (Y : Type uC) [TopologicalSpace Y]
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{uC + 1}] :
    IsGrothendieckAbelian.{uC + 1}
      (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{uC + 1}) :=
  opensGrothendieckProof Y

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [f.IsContinuous J K] [f.IsCocontinuous J K]
variable [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor K AddCommGrpCat.{w}]
variable [HasLimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasLimitsOfShape Dᵒᵖ AddCommGrpCat.{w}]
variable [IsGrothendieckAbelian (Sheaf J AddCommGrpCat.{w})]
variable [IsGrothendieckAbelian (Sheaf K AddCommGrpCat.{w})]

end CategoryTheory.Sheaf
