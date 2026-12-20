/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Base change of cocones of algebraic spaces

A cocone `(X, X_i ⟶ X)` in `Over B` may be recast as a diagram over the apex
`X`, then pulled back along a test morphism `U ⟶ X` to a cocone in `Over B`
with apex `U`. Pairwise overlaps of a family over `X` are the fibre products
`U_a ×_X U_b`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

variable {J : Type v} [Category.{v} J] {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {D : J ⥤ Over B}

/-- The triangle witnessing that a transition map of `D` is a morphism over the
apex of `c`. -/
private theorem toOverApex_w (c : Cocone D) {i j : J} (hij : i ⟶ j) :
    (D.map hij).left ≫ (c.ι.app j).left = (c.ι.app i).left :=
  congrArg (fun k : D.obj i ⟶ c.pt ↦ k.left) (c.w hij)

/-- The diagram `i ↦ X_i` of a cocone `(X, X_i ⟶ X)`, viewed in the slice over
the apex `X`. -/
def toOverApex (c : Cocone D) : J ⥤ Over c.pt.left :=
  Functor.toOver (D ⋙ Over.forget B) c.pt.left
    (fun i ↦ (c.ι.app i).left) (by
      intro i j hij
      exact toOverApex_w c hij)

/-- The object of `toOverApex c` at `i` is the cocone leg `X_i ⟶ X`. -/
theorem toOverApex_obj (c : Cocone D) (i : J) :
    (toOverApex c).obj i = Over.mk (c.ι.app i).left :=
  rfl

/-- The objects of `toOverApex c` are the cocone legs, and the transition maps
are the underlying morphisms of `D`. -/
theorem toOverApex_spec (c : Cocone D) (i : J) {j : J} (hij : i ⟶ j) :
    (toOverApex c).obj i = Over.mk (c.ι.app i).left ∧
      ((toOverApex c).map hij).left = (D.map hij).left :=
  ⟨rfl, rfl⟩

/-- The canonical morphism `U_a ×_X U_b ⟶ X` of a family over `X`. -/
def overlapHom {X : AlgebraicSpace S} {ι : Type w} (family : ι → Over X)
    (a b : ι) :
    overPullbackObj (family b).hom (family a) ⟶ X :=
  overPullbackFst (family b).hom (family a) ≫ (family a).hom

/-- The overlap morphism equals both projections composed with the family
maps to `X`. -/
theorem overlapHom_spec {X : AlgebraicSpace S} {ι : Type w}
    (family : ι → Over X) (a b : ι) :
    overlapHom family a b =
        overPullbackFst (family b).hom (family a) ≫ (family a).hom ∧
      overlapHom family a b =
        overPullbackSnd (family b).hom (family a) ≫ (family b).hom :=
  ⟨rfl, (ReasLibPullback.isPullback (family a).hom (family b).hom).w⟩

end AlgebraicGeometry.AlgebraicSpace
