/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Embedding
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Special-cocontinuous site factorizations

This module owns replacement-site factorizations of morphisms of topoi through
a subcanonical finite-limit site.  It is independent of a particular chapter
construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Functor.IsDenseSubsite

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace MorphismOfTopoiIn.Factorization

/-- Lemma 7.29.6 (03A2): a replacement-site factorization of a morphism of
topoi through a subcanonical finite-limit site. -/
structure SpecialSite
    (f : MorphismOfTopoiIn.{u₂, u₁, v₂, v₁, max (max u₁ v₁) (max u₂ v₂)} K J) where
  /-- The carrier of the replacement site. -/
  carrier : Type (max (max u₁ v₁) (max u₂ v₂))
  /-- The category structure on the replacement carrier. -/
  [category : Category carrier]
  /-- The replacement Grothendieck topology. -/
  topology : GrothendieckTopology carrier
  /-- The replacement topology is subcanonical. -/
  [subcanonical : topology.Subcanonical]
  /-- The replacement site has finite limits. -/
  [finiteLimits : HasFiniteLimits carrier]
  /-- The comparison functor from the source site. -/
  source : C ⥤ carrier
  /-- The source comparison is special cocontinuous. -/
  [sourceSpecial : source.IsSpecialCocontinuous J topology]
  /-- Under source subcanonicity, the source comparison is fully faithful. -/
  sourceFullyFaithful_of_subcanonical : J.Subcanonical → source.FullyFaithful
  /-- The functor presenting the target-side inverse-image construction. -/
  target : D ⥤ carrier
  /-- The target functor is continuous for selected precoverages. -/
  targetContinuous : Functor.Precoverage.IsContinuous target K.toPrecoverage topology.toPrecoverage
  /-- The target functor preserves pullbacks. -/
  targetPreservesPullbacks : PreservesLimitsOfShape WalkingCospan target
  /-- The target functor maps terminal objects to terminal objects. -/
  targetMapsTerminal :
    ∀ X : D, Limits.IsTerminal X → Nonempty (Limits.IsTerminal (target.obj X))
  /-- With pullbacks on the original target site, the target functor is continuous. -/
  targetIsContinuous_of_hasPullbacks : Limits.HasPullbacks D → target.IsContinuous K topology
  /-- The lower morphism of topoi in the factorization. -/
  lower :
    MorphismOfTopoiIn.{u₂, max (max u₁ v₁) (max u₂ v₂), v₂,
      max (max u₁ v₁) (max u₂ v₂), max (max u₁ v₁) (max u₂ v₂)} K topology
  /-- The inverse-image factorization square. -/
  square :
    CatCommSq
      (𝟭 (Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂)))))
      lower.inverseImageFunctor.obj
      f.inverseImageFunctor.obj
      (source.sheafPushforwardContinuous
        (Type (max (max u₁ v₁) (max u₂ v₂))) J topology)

attribute [instance] SpecialSite.category
attribute [instance] SpecialSite.subcanonical
attribute [instance] SpecialSite.finiteLimits
attribute [instance] SpecialSite.sourceSpecial

namespace SpecialSite

end SpecialSite

/-- Remark 7.29.8 (03CK): a common replacement site for an equivalence of
topoi, with special-cocontinuous presentations from both source sites. -/
structure CommonSite
    (f : MorphismOfTopoiIn.{u₂, u₁, v₂, v₁, max (max u₁ v₁) (max u₂ v₂)} K J) where
  /-- The carrier of the common replacement site. -/
  carrier : Type (max (max u₁ v₁) (max u₂ v₂))
  /-- The category structure on the common replacement carrier. -/
  [category : Category.{max (max (max u₁ u₂) v₁) v₂} carrier]
  /-- The common replacement topology. -/
  topology : GrothendieckTopology carrier
  /-- The common replacement topology is subcanonical. -/
  [subcanonical : topology.Subcanonical]
  /-- The common replacement site has finite limits. -/
  [finiteLimits : HasFiniteLimits carrier]
  /-- The special-cocontinuous comparison from the source site. -/
  source : C ⥤ carrier
  /-- The source comparison is special cocontinuous. -/
  [sourceSpecial : source.IsSpecialCocontinuous J topology]
  /-- The special-cocontinuous comparison from the target site. -/
  target : D ⥤ carrier
  /-- The target comparison is special cocontinuous. -/
  [targetSpecial : target.IsSpecialCocontinuous K topology]
  /-- The inverse-image factorization square through the common site. -/
  square :
    CatCommSq
      (target.sheafPushforwardContinuous
        (Type (max (max u₁ v₁) (max u₂ v₂))) K topology)
      (MorphismOfTopoiIn.id topology).inverseImageFunctor.obj
      f.inverseImageFunctor.obj
      (source.sheafPushforwardContinuous
        (Type (max (max u₁ v₁) (max u₂ v₂))) J topology)

attribute [instance] CommonSite.category
attribute [instance] CommonSite.subcanonical
attribute [instance] CommonSite.finiteLimits
attribute [instance] CommonSite.sourceSpecial
attribute [instance] CommonSite.targetSpecial

namespace CommonSite

section Comparison

variable {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
  (f : MorphismOfTopoiIn K J)
  (source : C ⥤ C') [source.IsSpecialCocontinuous J J']
  [∀ P : Cᵒᵖ ⥤ Type w, source.op.HasPointwiseRightKanExtension P]
  (target : D ⥤ C') [target.IsSpecialCocontinuous K J']
  [∀ P : Dᵒᵖ ⥤ Type w, target.op.HasPointwiseRightKanExtension P]
  (sq :
    CatCommSq
      (target.sheafPushforwardContinuous (Type w) K J')
      (MorphismOfTopoiIn.id J').inverseImageFunctor.obj
      f.inverseImageFunctor.obj
      (source.sheafPushforwardContinuous (Type w) J J'))

/-- The base-change (mate) transformation of a common-site inverse-image square with respect to
the continuous/cocontinuous pushforward adjunctions of `target` and `source`. -/
noncomputable def cocontinuousComparison :
    target.sheafPushforwardCocontinuous (Type w) K J' ⟶
      f.inverseImageFunctor.obj ⋙ source.sheafPushforwardCocontinuous (Type w) J J' :=
  (mateEquiv (target.sheafAdjunctionCocontinuous (Type w) K J')
    (source.sheafAdjunctionCocontinuous (Type w) J J')
    (CatCommSq.iso (self := sq) _ _ _ _).inv)

end Comparison

end CommonSite

end MorphismOfTopoiIn.Factorization

namespace Functor.IsDenseSubsite

end Functor.IsDenseSubsite

end CategoryTheory
