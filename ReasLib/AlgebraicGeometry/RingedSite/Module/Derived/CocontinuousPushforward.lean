/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.CocontinuousPushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

/-!
# Preliminaries for cocontinuous pushforward on derived categories

This file sets up the site hypotheses for derived cocontinuous pushforward of
module sheaves. Under the universe bound it obtains local smallness and limits
of additive groups indexed by the comma categories of a small model. It also
identifies the maps inverted by sheafification of abelian presheaves with the
locally bijective maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open RingedSite.Hom

noncomputable section

universe u z

namespace RingedSite.Cocontinuous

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

/-- On an essentially small site, sheafification inverts exactly the locally bijective maps. -/
private instance locallyBijective {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{z} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall J

variable [UnivLE.{u + 1, z}]

variable {C' D' : Type (u + 1)} [Category.{u} C'] [Category.{u} D']
variable (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable (f : C' ⥤ D') [f.IsContinuous J' K'] [f.IsCocontinuous J' K']
variable (R : Sheaf J' RingCat.{u}) (S : Sheaf K' RingCat.{u})
variable (α : R ⟶ (f.sheafPushforwardContinuous RingCat.{u} J' K').obj S)
variable [h_coeff : IsIso α]
variable [HasSheafify J' AddCommGrpCat.{z}] [HasSheafify K' AddCommGrpCat.{z}]
variable [∀ P : C'ᵒᵖ ⥤ AddCommGrpCat.{z}, f.op.HasPointwiseRightKanExtension P]
variable [(f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').Additive]
variable [(f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').Additive]
variable [PreservesFiniteLimits (SheafOfModules.pushforward.{z} α)]
variable [PreservesFiniteColimits (SheafOfModules.pushforward.{z} α)]

end RingedSite.Cocontinuous
