/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Affine-on-affine-schemes morphisms

This module records the affine-scheme pullback criterion for representable
morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- A morphism of algebraic spaces is affine on affine schemes when every
represented pullback along a morphism from an affine scheme is affine. -/
def isAffineOnAffineSchemes : Prop :=
  ∀ ⦃Z W : Over S⦄ [IsAffine Z.left] (ξ : yoneda.obj Z ⟶ Y.functorOfPoints)
    (fst : yoneda.obj W ⟶ X.functorOfPoints) (snd : W ⟶ Z),
    IsPullback fst (yoneda.map snd) f ξ → IsAffine W.left

namespace isAffineOnAffineSchemes

end isAffineOnAffineSchemes

end AlgebraicGeometry.AlgebraicSpace
