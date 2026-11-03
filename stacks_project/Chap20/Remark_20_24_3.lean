/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.ExtensionByInitial
public import ReasLib.Topology.OpenCover.LocallyFinite
public import ReasLib.CategoryTheory.Limits.CoproductToProduct
public import stacks_project.Chap20.Open_cover_module_cech_explicit

/-!
# Locally finite Čech terms as coproducts

@stack 02FT
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

universe u v w

namespace AlgebraicGeometry

/- Domain-style sampling for Remark 20.24.3:
- primary domain: locally finite coproduct-to-product comparisons for direct images from open
  subspaces, and the resulting comparison for module-valued Čech terms on a ringed space;
- sampled owner declarations:
  `modulePushforwardFromOpen`,
  `moduleRestrictionToOpen`,
  `SheafOfModules.pushforward`,
  `cechIntersection`,
  `openCoverModuleCechTerm`;
- best owner abstraction: the degree-`p` Čech term should remain the chapter owner
  `openCoverModuleCechTerm 𝒰 ℱ p`; the locally finite coproduct presentation is only a bridge to
  that owner, and the open-subspace restriction/pushforward pieces are derived from the existing
  Chapter 6/20 owners rather than new primitive data.

Source/core/bridge triage:
- `source-facing`: the locally finite isomorphism statements and the Čech-term comparison theorem;
- `core/canonical`: `Limits.coproductToProduct`, `openCoverModuleCechTerm`,
  `modulePushforwardFromOpen`,
  `moduleRestrictionToOpen`, `SheafOfModules.pushforward`, `cechIntersection`;
- `bridge/view`: `openPushforwardCoproductToProduct` and `openCoverModuleCechTermComparison`. -/

section

variable {X : TopCat.{u}} {ι : Type u}

/-- The family `i ↦ (j_i)_* ℱ i` of pushforwards from the open subspaces `U i ⊆ X`. -/
abbrev openPushforwardFamily
    (U : ι → Opens X)
    (ℱ : ∀ i, (space (U i)).Sheaf AddCommGrpCat.{u}) :
    ι → X.Sheaf AddCommGrpCat.{u} :=
  fun i ↦
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (inclusion (U i))).obj (ℱ i)

variable (U : ι → Opens X)
variable (ℱ : ∀ i, (space (U i)).Sheaf AddCommGrpCat.{u})
variable [HasCoproduct (openPushforwardFamily U ℱ)]
variable [HasProduct (openPushforwardFamily U ℱ)]

/-- The canonical map from the coproduct of pushed-forward abelian sheaves to the product of the
same family. -/
def openPushforwardCoproductToProduct :
    ∐ openPushforwardFamily U ℱ ⟶ ∏ᶜ openPushforwardFamily U ℱ :=
  coproductToProduct (openPushforwardFamily U ℱ)

-- Proof sketch: on the open `V`, sections of each summand are sections on `V ∩ U i`, and local
-- finiteness implies that every section of the coproduct sheaf has only finitely many nonzero
-- components near each point. Hence the canonical map from sections of the coproduct sheaf to the
-- product of the section groups is bijective.

-- Proof sketch: the previous sections computation holds for every open `V ⊆ X`. Since the
-- forgetful functor from abelian sheaves to presheaves reflects isomorphisms, the canonical map
-- from the coproduct of the pushed-forward sheaves to their product is therefore an isomorphism.

end

namespace RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u}

local notation "ModX" => X.Modules

variable (𝒰 : ι → Opens X.carrier) (ℱ : ModX) (p : ℕ)
variable [HasProduct (openCoverModuleCechSummand 𝒰 ℱ p)]
variable [HasCoproduct (openCoverModuleCechSummand 𝒰 ℱ p)]

/-- The canonical map from the coproduct model of the degree-`p` Čech term to the canonical
owner `openCoverModuleCechTerm 𝒰 ℱ p`. -/
abbrev openCoverModuleCechTermComparison
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) (p : ℕ)
    [HasCoproduct (openCoverModuleCechSummand 𝒰 ℱ p)] :
    ∐ openCoverModuleCechSummand 𝒰 ℱ p ⟶ openCoverModuleCechTerm 𝒰 ℱ p :=
  coproductToProduct (openCoverModuleCechSummand 𝒰 ℱ p)

-- Proof sketch: apply the previous comparison theorem to the locally finite family of finite
-- intersections `U_{i₀} ∩ ⋯ ∩ U_{i_p}` and to the restricted sheaves on those intersections. This
-- turns the product Čech term into the corresponding coproduct term.

end RingedSpace

end AlgebraicGeometry
