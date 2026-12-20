/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Opens.Identity
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Direct and inverse images for self-maps fixing opens

If the preimage of every open under a continuous self-map is that open itself, then the
induced map on opens is naturally isomorphic to the identity. This gives a natural
isomorphism between direct image and the identity functor on sheaves of abelian groups.
Inverse image is left adjoint to direct image, so uniqueness of left adjoints gives a
natural isomorphism between inverse image and the identity as well.
-/

@[expose] public section

open CategoryTheory TopologicalSpace TopCat

noncomputable section

universe u

namespace TopCat.Sheaf

/-- Direct image of abelian sheaves along a self-map that preserves every open is
canonically the identity functor. -/
def pushforwardIsoOfPreimageEq {X : TopCat.{u}} (g : X ⟶ X)
    (hg : ∀ U : Opens X, (Opens.map g).obj U = U) :
    pushforward AddCommGrpCat.{u} g ≅ 𝟭 (X.Sheaf AddCommGrpCat.{u}) :=
  Functor.sheafPushforwardContinuousId' (Opens.mapIsoIdOfPreimageEq g hg)
    AddCommGrpCat.{u} (Opens.grothendieckTopology X)

/-- Inverse image of abelian sheaves along a self-map that preserves every open is
canonically the identity functor, as the unique left adjoint of the identity. -/
def pullbackIsoOfPreimageEq {X : TopCat.{u}} (g : X ⟶ X)
    (hg : ∀ U : Opens X, (Opens.map g).obj U = U) :
    pullback AddCommGrpCat.{u} g ≅ 𝟭 (X.Sheaf AddCommGrpCat.{u}) :=
  Adjunction.leftAdjointUniq
    ((pullbackPushforwardAdjunction AddCommGrpCat.{u} g).ofNatIsoRight
      (pushforwardIsoOfPreimageEq g hg))
    Adjunction.id

end TopCat.Sheaf
