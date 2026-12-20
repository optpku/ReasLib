/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Topology.Opens.Inclusion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized

/-!
# Modules on open subspaces

This module provides the canonical restriction functor for sheaves of modules along an open
subspace inclusion and its comparison with the open-embedding model. The explicit extension-by-zero
construction and its adjunction are owned by
`SheafOfModules.OpenSubset.ExtensionByZero`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.OpenSubset.Restriction

/-- The site sheaf underlying a sheaf of rings on a topological space. -/
abbrev onSite {Y : TopCat.{u}} (R : TopCat.Sheaf RingCat.{u} Y) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  R

variable {X : TopCat.{u}} (U : Opens X) (𝒪 : TopCat.Sheaf RingCat.{u} X)

/-- The unit of the sheaf pullback-pushforward adjunction for the open inclusion. -/
noncomputable abbrev inclusionUnit :
    onSite 𝒪 ⟶ ((Opens.map U.inclusion').sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).obj
        (onSite ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪)

/-- For an open subset `U ⊆ X`, the restriction functor on sheaves of `𝒪`-modules to `U` is the
inverse-image functor along the open
inclusion `j : U ↪ X`, modeled by the pullback of module sheaves along the unit
`𝒪 ⟶ j_* j^{-1} 𝒪`. -/
noncomputable abbrev functor :
    SheafOfModules.{u} (onSite 𝒪) ⥤
      SheafOfModules.{u} (onSite ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)) :=
  SheafOfModules.pullback.{u} (F := Opens.map U.inclusion') (inclusionUnit U 𝒪)

/-- The concrete restriction functor on module sheaves obtained from the open-embedding model.

Unlike `functor U 𝒪`, this uses the pullback comparison induced directly by the open embedding;
`openEmbeddingIso U 𝒪` identifies the two restriction models. -/
noncomputable abbrev openEmbeddingFunctor :
    SheafOfModules.{u} (onSite 𝒪) ⥤
      SheafOfModules.{u} (onSite ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)) :=
  SheafOfModules.pushforward.{u} (F := U.isOpenEmbedding.functor)
    (J := Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
    (K := Opens.grothendieckTopology X)
    (S := onSite ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)) (R := onSite 𝒪)
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom)

/-- The restriction owner is the pullback side of the canonical pullback/pushforward adjunction
for the open inclusion
`U ↪ X`. -/
noncomputable def adjunction :
    functor U 𝒪 ⊣ SheafOfModules.pushforward.{u} (F := Opens.map U.inclusion') (inclusionUnit U 𝒪) :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (F := Opens.map U.inclusion') (inclusionUnit U 𝒪)

-- Proof sketch: besides the extension-by-zero adjunction sought below, restriction already comes
-- with its canonical left-adjoint structure from the pullback/direct-image formalism.

/-- On presheaf sections,
the open-map pullback comparison sends the presheaf pullback adjunction unit to restriction along
the opens-adjunction counit. -/
private abbrev open_embedding_presheaf_unit_app
    (W : Opens X) :
    𝒪.obj.obj (Opposite.op W) ⟶
      ((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).obj
        (Opposite.op ((Opens.map U.inclusion').obj W)) :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪.obj).app
    (Opposite.op W)

/-- The presheaf pullback
adjunction unit evaluated on the image open `U ∩ W`. -/
private abbrev open_embedding_presheaf_unit_functor_app
    (V : Opens ((Opens.toTopCat X).obj U)) :
    (U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V) ⟶
      ((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).obj
        (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V))) :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪.obj).app
    (Opposite.op (U.isOpenEmbedding.functor.obj V))

-- Proof sketch: this is the module-valued analogue of the open-immersion restriction functor for
-- sheaves of sets and algebraic structures. One proves that for an open inclusion `j : U ↪ X`,
-- restriction of `𝒪`-modules has a left adjoint given by extension by zero, hence the displayed
-- restriction functor is a right adjoint.

end SheafOfModules.OpenSubset.Restriction
