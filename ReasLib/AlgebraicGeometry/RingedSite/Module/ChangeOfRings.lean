/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.CategoryTheory.Sites.Ringed.Map

/-!
# Change of rings on a ringed site

This module contains same-site change-of-rings constructions for sheaves of
modules. The site and its structure sheaves are arbitrary.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {O O' : Sheaf J RingCat.{w}}

/-- A morphism of ring sheaves on one site, written in the adjoint structure-map orientation
required by a morphism of ringed sites. -/
@[stacks 03CZ "same-site ringed-site structure map"]
abbrev structureMap (α : O ⟶ O') :
    O ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{w} J J).obj O' :=
  α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app O'

end RingedSite.SameSite

namespace SheafOfModules.RingedSite

section Extension

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₀ O₁ O₂ : Sheaf J CommRingCat.{w}}

end Extension

section

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]

namespace Coextension

/-- The restriction–coextension Hom equivalence associated to an explicitly
supplied right adjoint of same-site restriction of scalars.  This is the choice-free categorical
core with respect to adjoint selection: the coextension functor and its adjunction are data,
rather than being recovered from an existential `Functor.IsLeftAdjoint` witness. -/
@[stacks 0932 "restriction-coextension Hom equivalence"]
def homEquiv
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    (G : ringedSiteModuleCategory J 𝒪') (F : ringedSiteModuleCategory J 𝒪) :
    ((restrictionAlong α).obj G ⟶ F) ≃ (G ⟶ H.obj F) :=
  adj.homEquiv G F

end Coextension

namespace coextendAlong

end coextendAlong

-- `Coextension.homEquiv` is the explicit, choice-free categorical core.  The convenience API
-- `coextendAlong` uses the canonical global `restrictionAlong_isLeftAdjoint` instance and hence
-- selects `Functor.rightAdjoint`; its data may depend on `Classical.choice`, while the deferred
-- existence theorem contributes proof debt only through the instance argument.

end

end SheafOfModules.RingedSite
