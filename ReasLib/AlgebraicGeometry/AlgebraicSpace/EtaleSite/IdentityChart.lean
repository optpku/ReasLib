/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-!
# Identity charts in small étale presentations

A scheme over the base has a canonical identity chart. Morphisms in a small étale
presentation induce arrows from the postcomposition of these identity charts. These
actual site objects and arrows support reconstruction of both sheaves and modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing

variable {S : Scheme.{u}}

/-- The morphism of algebraic spaces induced by an identity in `Over S` is the identity. -/
theorem ofOverMap_id (U : Over S) : ofOverMap (𝟙 U) = 𝟙 (ofOver U) :=
  CategoryTheory.Functor.map_id yoneda U

/-- The morphism of algebraic spaces induced by a composite in `Over S` is the composite. -/
theorem ofOverMap_comp {U V W : Over S} (f : V ⟶ U) (g : W ⟶ V) :
    ofOverMap (g ≫ f) = ofOverMap g ≫ ofOverMap f :=
  CategoryTheory.Functor.map_comp yoneda g f

/-- The triangle identity in `X_étale` as a morphism of algebraic spaces. -/
theorem ofOverMap_triangle {X : AlgebraicSpace S} {U V : smallEtaleSite X} (f : V ⟶ U) :
    ofOverMap f.left ≫ U.hom = V.hom :=
  f.w.trans (Category.comp_id V.hom)

variable {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing
