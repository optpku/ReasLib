/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Representability.OpenCover
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Representability.OnSchemes
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ZariskiTopology
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.Scheme.BigZariski.Subfunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local representability criteria on locally ringed spaces

This leaf packages the locally-ringed-space forms of the open-immersion and
covering predicates, their restriction to schemes, and the resulting local
representability criterion.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.LocallyRingedSpace.Hom
open CategoryTheory.Functor CategoryTheory.Subfunctor

universe u v w

namespace AlgebraicGeometry.LocallyRingedSpace.BigZariski.Subfunctor

variable {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v}

/-- An open restriction `X|_U` represents membership in `H` after pulling back the section `ξ`
when a morphism to `X` factors through `X|_U` exactly when the pulled-back section belongs to
`H`. This is the specification owner for the locally-ringed-space representing-open API. -/
@[stacks 01JK "locally-ringed-space representing-open specification"]
def RepresentsOpen (H : CategoryTheory.Subfunctor F) {X : LocallyRingedSpace.{u}}
    (ξ : F.obj (op X)) (U : Opens X) : Prop :=
  ∀ ⦃Y : LocallyRingedSpace.{u}⦄ (f : Y ⟶ X),
    (∃ lift : Y ⟶ X.restrict U.isOpenEmbedding,
      lift ≫ X.ofRestrict U.isOpenEmbedding = f) ↔
        F.map f.op ξ ∈ H.obj (op Y)

/-- A subfunctor of a locally-ringed-space functor is represented by open immersions when pullback
membership is detected by factorization through a chosen open restriction. -/
@[stacks 01JK "Zariski-open subfunctor on locally ringed spaces"]
def IsZariskiOpen (H : CategoryTheory.Subfunctor F) : Prop :=
  ∀ ⦃X : LocallyRingedSpace.{u}⦄ (ξ : F.obj (op X)),
    ∃ U : Opens X, RepresentsOpen H ξ U

/-- The canonical representing open restriction supplied by a Zariski-open subfunctor. Its
defining choice is exposed only through the specification and uniqueness API below. -/
@[stacks 01JK "representing open of an LRS Zariski-open subfunctor"]
noncomputable def IsZariskiOpen.representingOpen
    {H : CategoryTheory.Subfunctor F} (hH : IsZariskiOpen H)
    {X : LocallyRingedSpace.{u}} (ξ : F.obj (op X)) : Opens X :=
  Classical.choose (hH ξ)

/-- A family of subfunctors covers a locally-ringed-space functor when every section belongs to a
member of the family after restriction along an open cover. -/
@[stacks 01JK "Zariski cover on locally ringed spaces"]
def IsZariskiCover {I : Type w} (H : I → CategoryTheory.Subfunctor F) : Prop :=
  ∀ ⦃X : LocallyRingedSpace.{u}⦄ (ξ : F.obj (op X)),
    ∃ U : I → Opens X, IsOpenCover U ∧
      ∀ i : I,
        F.map (X.ofRestrict (U i).isOpenEmbedding).op ξ ∈
          (H i).obj (op (X.restrict (U i).isOpenEmbedding))

end AlgebraicGeometry.LocallyRingedSpace.BigZariski.Subfunctor

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace AlgebraicGeometry.LocallyRingedSpace.LocalRepresentability

end AlgebraicGeometry.LocallyRingedSpace.LocalRepresentability
