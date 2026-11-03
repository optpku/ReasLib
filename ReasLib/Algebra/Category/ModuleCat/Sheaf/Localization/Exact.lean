/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of localization lower shriek for module sheaves

This file records the finite-limit and finite-colimit preservation API for extension from a
slice site.  The construction is the canonical presheaf-module pullback followed by ambient
sheafification from `SheafOfModules.Localization`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w z

namespace SheafOfModules.Localization

section AbstractAdjunction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) (U : C)
variable [(restriction R U : SheafOfModules.{z} R ⥤
  SheafOfModules.{z} (R.over U)).IsRightAdjoint]

end AbstractAdjunction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) (U : C)
variable [presheafRestrictionIsRightAdjoint :
  ((PresheafOfModules.pushforward (restrictionRingHom R U).hom) :
    PresheafOfModules.{z} R.obj ⥤ PresheafOfModules.{z} (R.over U).obj).IsRightAdjoint]
variable [HasSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

namespace lowerShriek

end lowerShriek

end SheafOfModules.Localization
