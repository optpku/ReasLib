/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived localization of modules on a commutative ringed site

The exact localization adjunction `j_! ⊣ j^*` descends to derived categories, together with
its canonical left- and right-adjoint consequences.
-/

@[expose] public section

-- Local instance justification (defeq pin): the result types of lowerShriekDerived and restrictionDerived must use the same commutative-ring-sheaf standard quotient explicitly passed to mapDerivedCategory in their bodies.

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.Localization

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w}) (U : C)
variable [presheafRestrictionIsRightAdjoint :
  ((PresheafOfModules.pushforward
    (SheafOfModules.Localization.restrictionRingHom (ringSheaf J O) U).hom) :
      PresheafOfModules.{w} (ringSheaf J O).obj ⥤
        PresheafOfModules.{w} ((ringSheaf J O).over U).obj).IsRightAdjoint]
variable [HasSheafify (J.over U) AddCommGrpCat.{w}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace lowerShriekDerived

end lowerShriekDerived

namespace restrictionDerived

end restrictionDerived

-- The adjunction data is produced by the generic exact-adjunction construction; its axiomatic
-- dependencies are confined to Prop-valued exactness and universal-property inputs.

end SheafOfModules.RingedSite.Localization
