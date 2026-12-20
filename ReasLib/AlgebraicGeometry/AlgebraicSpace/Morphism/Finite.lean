/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Integral and finite morphisms of algebraic spaces

A morphism of algebraic spaces is integral, respectively finite, when every
base change along an affine scheme is representable by an affine scheme
integral, respectively finite, over that scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A base change of `f` along `g : yoneda.obj Z ⟶ Y.functorOfPoints` is
representable by an affine scheme integral over `Z`. -/
def isAffineIntegralOver {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {Z : Over S} (g : yoneda.obj Z ⟶ Y.functorOfPoints) : Prop :=
  ∃ (W : Over S) (snd : W ⟶ Z) (fst : yoneda.obj W ⟶ X.functorOfPoints),
    IsPullback fst (yoneda.map snd) f g ∧
      IsAffine W.left ∧ AlgebraicGeometry.IsIntegralHom snd.left

namespace isAffineIntegralOver

end isAffineIntegralOver

/-- A base change of `f` along `g : yoneda.obj Z ⟶ Y.functorOfPoints` is
representable by an affine scheme finite over `Z`. -/
def isAffineFiniteOver {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {Z : Over S} (g : yoneda.obj Z ⟶ Y.functorOfPoints) : Prop :=
  ∃ (W : Over S) (snd : W ⟶ Z) (fst : yoneda.obj W ⟶ X.functorOfPoints),
    IsPullback fst (yoneda.map snd) f g ∧
      IsAffine W.left ∧ AlgebraicGeometry.IsFinite snd.left

namespace isAffineFiniteOver

end isAffineFiniteOver

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is integral if every
base change along an affine scheme is representable by an affine scheme
integral over that scheme. -/
@[mk_iff]
class IsIntegralHom {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop where
  /-- Every base change of `f` along an affine scheme is representable by an
  affine scheme integral over that scheme. -/
  affine_integral {Z : Over S} [IsAffine Z.left]
      (g : yoneda.obj Z ⟶ Y.functorOfPoints) : isAffineIntegralOver f g

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is finite if every
base change along an affine scheme is representable by an affine scheme
finite over that scheme. -/
@[mk_iff]
class IsFinite {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` along an affine scheme is representable by an
  affine scheme finite over that scheme. -/
  affine_finite {Z : Over S} [IsAffine Z.left]
      (g : yoneda.obj Z ⟶ Y.functorOfPoints) : isAffineFiniteOver f g

namespace IsIntegralHom

end IsIntegralHom

namespace IsFinite

end IsFinite

end AlgebraicGeometry.AlgebraicSpace
