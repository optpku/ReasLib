/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck

/-!
# Base-change comparison for étale restriction of small étale sheaves

A cartesian square of algebraic spaces with étale bottom edge induces a canonical
morphism `(f_small,* ℱ)|_{Y'} ⟶ f'_small,* (ℱ|_{X'})` of sheaves on `Y'_étale`, and
the matching comparison of higher direct images and of inverse images.
-/

-- Local declaration justification (metaprogramming implementation): exposed constructions
-- retain private Prop-valued naturality laws and continuity certificates; Lean's module
-- visibility check must permit these private proofs without making them public API.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The functor-of-points map `X' ×_{Y'} V' ⟶ X ×_Y V'` induced by a cartesian square. -/
def etaleBaseChangeRestrictMapNat (h_cart : IsPullback h f' f g) [Etale g] [Etale h]
    (V' : smallEtaleSite Y') :
    etaleBaseChangeFunctorOfPoints f' V' ⟶
      etaleBaseChangeFunctorOfPoints f ((etaleRestriction g).obj V') :=
  pullback.map (homFunctor f') (homFunctor V'.hom) (homFunctor f)
    (homFunctor ((etaleRestriction g).obj V').hom) h (𝟙 _) g h_cart.w.symm
    (Category.id_comp _).symm

end AlgebraicGeometry.AlgebraicSpace
