/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# Pushforward and inverse image on complexes of abelian sheaves

For a continuous and cocontinuous functor of sites, this file gives two functors
from homotopy categories to derived categories of abelian sheaves. The
pushforward uses the additive sheaf functor from cocontinuity, and the inverse
image in the opposite direction uses the additive sheaf functor from
continuity. Each applies the corresponding sheaf functor to cochain complexes
and then localizes at quasi-isomorphisms in the target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u z

namespace CategoryTheory.Functor.AbelianPushforward

/-- A site whose object universe is bounded by the coefficient universe is locally small there. -/
private instance siteLocallySmall {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] : LocallySmall.{z} C :=
  ⟨fun U V ↦ @Small.trans_univLE.{u + 1, z, u} (U ⟶ V) inferInstance inferInstance⟩

/-- Comma categories over a small model of a site admit limits of additive groups. -/
private instance smallModelCommaLimits {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] (V : Cᵒᵖ) :
    HasLimitsOfShape (StructuredArrow V (equivSmallModel.{z} C).inverse.op)
      AddCommGrpCat.{z} :=
  HasLimitsOfShape.of_small _ _

/-- Abelian sheaves on a site contained in the coefficient universe are Grothendieck abelian. -/
private instance sheafGrothendieck {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{z}] :
    IsGrothendieckAbelian.{z} (Sheaf J AddCommGrpCat.{z}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat.{z}

variable [UnivLE.{u + 1, z}]

variable {C' D' : Type (u + 1)} [Category.{u} C'] [Category.{u} D']
variable (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable (f : C' ⥤ D') [f.IsContinuous J' K'] [f.IsCocontinuous J' K']
variable [HasSheafify J' AddCommGrpCat.{z}] [HasSheafify K' AddCommGrpCat.{z}]
variable [∀ P : C'ᵒᵖ ⥤ AddCommGrpCat.{z}, f.op.HasPointwiseRightKanExtension P]
variable [(f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').Additive]
variable [(f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').Additive]

/-- Homotopy-to-derived presentation of cocontinuous abelian pushforward. -/
abbrev toDerived :
    HomotopyCategory (Sheaf J' AddCommGrpCat.{z}) (up ℤ) ⥤
      DerivedCategory (Sheaf K' AddCommGrpCat.{z}) :=
  (f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
      (up ℤ) ⋙
    DerivedCategory.Qh

/-- Homotopy-to-derived presentation of continuous abelian inverse image. -/
abbrev inverseImageToDerived :
    HomotopyCategory (Sheaf K' AddCommGrpCat.{z}) (up ℤ) ⥤
      DerivedCategory (Sheaf J' AddCommGrpCat.{z}) :=
  (f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
      (up ℤ) ⋙
    DerivedCategory.Qh

end CategoryTheory.Functor.AbelianPushforward
