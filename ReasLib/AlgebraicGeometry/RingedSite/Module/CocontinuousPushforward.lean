/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Components of cocontinuous pushforward for sheaves of modules

For a continuous and cocontinuous functor `f : C' ⥤ D'` between sites and
sheaves of rings `R` and `S` on the respective sites, this file defines
the underlying abelian sheaf used in the cocontinuous pushforward of an
`R`-module sheaf. It applies the cocontinuous pushforward to the sheaf of
abelian groups obtained by forgetting the module structure, and provides
its evaluation at a target object.

Given a coefficient isomorphism from `R` to the continuous pushforward of
`S`, a structured arrow `y ⟶ f.op.obj x` induces a ring homomorphism
`S(y) ⟶ R(x)`. The map first restricts sections of `S` along the arrow
and then applies the inverse coefficient isomorphism at `x`. This gives
the map along which scalars can be restricted from `R(x)` to `S(y)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory

noncomputable section

universe u z

namespace RingedSite.Cocontinuous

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

/-- Cocontinuous abelian pushforward of the underlying abelian sheaf of a module
sheaf. -/
abbrev modulePushforward.underlying (G : SheafOfModules.{z} R) :
    Sheaf K' AddCommGrpCat.{z} :=
  (f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').obj
    ((SheafOfModules.toSheaf R).obj G)

/-- The value of cocontinuous abelian pushforward at an object of the target
site. -/
abbrev modulePushforward.objUnderlying
    (G : SheafOfModules.{z} R) (y : D'ᵒᵖ) :
    AddCommGrpCat.{z} :=
  (modulePushforward.underlying J' K' f R G).obj.obj y

/-- The ring homomorphism `S(y) ⟶ R(x)` along a comma object, using the inverse
of the coefficient isomorphism. -/
def modulePushforward.coefficientMap (y : D'ᵒᵖ)
    (s : StructuredArrow y f.op) :
    S.obj.obj y ⟶ R.obj.obj s.right :=
  S.obj.map s.hom ≫ (inv α).hom.app s.right

end RingedSite.Cocontinuous
