/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cocontinuous functors of sites

This file owns the sheaf-theoretic functors and the induced morphism of topoi
attached to a cocontinuous functor of sites.  The coefficient-generic
pullback is separated from the set-valued adjunction and exactness API,
because the latter uses the canonical right-Kan-extension description of
cocontinuous pushforward.

## Main declarations

- `Functor.sheafPullbackCocontinuous` is the coefficient-generic sheafified
  pullback.
- `Functor.sheafPullbackCocontinuousAdjunction` and
  `Functor.sheafPullbackCocontinuous_exact` give its set-valued adjunction
  and exactness properties.
- `Functor.morphismOfTopoiInOfCocontinuous` packages the resulting geometric
  morphism.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- The coefficient-generic pullback of sheaves along a cocontinuous functor:
forget to presheaves, precompose along the opposite functor, and sheafify. -/
def sheafPullbackCocontinuous
    (G : C ⥤ D)
    (A : Type (w + 1)) [Category.{w} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify J A] :
    Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙
    (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙
    presheafToSheaf J A

section ContinuousCocontinuous

variable (G : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [G.IsContinuous J K] [G.IsCocontinuous J K]
variable [∀ F : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension F]

/-- The component of the comparison from cocontinuous pullback to continuous
pushforward for a functor of sites which has both properties. -/
noncomputable def CocontinuousPullback.comparisonApp
    (F : Sheaf K (Type w)) :
    (G.sheafPullbackCocontinuous (Type w) J K).obj F ⟶
      (G.sheafPushforwardContinuous (Type w) J K).obj F :=
  (G.pushforwardContinuousSheafificationCompatibility (Type w) J K).hom.app F.obj ≫
    (G.sheafPushforwardContinuous (Type w) J K).map (sheafificationIso F).inv

/- The structure is a proof-carrying presentation of the canonical comparison.  Its fields and
   the two small constructors are tagged separately so consumers can find the exact data/spec
   boundary without searching through the parent comparison declaration. -/

end ContinuousCocontinuous

section ContinuousCocontinuousEpimorphisms

variable {G : C ⥤ D}
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [G.IsContinuous J K]

namespace SheafPushforwardContinuous

end SheafPushforwardContinuous

end ContinuousCocontinuousEpimorphisms

section Cocontinuous

variable (G : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsCocontinuous J K]
variable [∀ F : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension F]

/-- The set-valued cocontinuous sheaf pullback is left adjoint to the
cocontinuous sheaf pushforward. -/
noncomputable def sheafPullbackCocontinuousAdjunction
    [HasWeakSheafify J (Type w)] :
    G.sheafPullbackCocontinuous (Type w) J K ⊣ G.sheafPushforwardCocontinuous (Type w) J K :=
  ((G.op.ranAdjunction (Type w)).comp (sheafificationAdjunction J (Type w))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K (Type w)) (Functor.FullyFaithful.id _)
    (Iso.refl _)
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).symm

end Cocontinuous

end CategoryTheory.Functor
