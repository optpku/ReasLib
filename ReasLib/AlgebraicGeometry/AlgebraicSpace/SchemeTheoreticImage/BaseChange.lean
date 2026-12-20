/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage

/-!
# Base-change comparison maps for scheme-theoretic images

A scheme-theoretic image factorization induces concrete comparison maps from
the pullback of its source to the pullback of its image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage

/-- The comparison `X ×_Y V ⟶ Z ×_Y V` induced by a scheme-theoretic image
factorization of `f`, as a morphism of chosen pullbacks. -/
def pullbackToImage {S : Scheme.{u}} {X Y Z V : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y)
    [IsSchemeTheoreticImage f toImage ι] (φ : V ⟶ Y) [HasPullback f φ]
    [HasPullback ι φ] : pullback f φ ⟶ pullback ι φ :=
  pullback.lift (pullback.fst f φ ≫ toImage) (pullback.snd f φ) (by
    rw [Category.assoc,
      IsSchemeTheoreticImage.fac (f := f) (toImage := toImage) (ι := ι)]
    exact pullback.condition)

/-- The comparison `X ×_Y V ⟶ Z ×_Y V` into the closed inverse image of `ι`
along a morphism `φ : V ⟶ Y`. -/
def pullbackToInverseImage {S : Scheme.{u}} {X Y Z V : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y)
    [IsSchemeTheoreticImage f toImage ι] [IsClosedImmersion ι] (φ : V ⟶ Y)
    [HasPullback f φ] : pullback f φ ⟶ inverseImage φ ι :=
  (inverseImage_isPullback φ ι).lift (pullback.snd f φ)
    (pullback.fst f φ ≫ toImage) (by
      symm
      rw [Category.assoc,
        IsSchemeTheoreticImage.fac (f := f) (toImage := toImage) (ι := ι)]
      exact pullback.condition)

end AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage
