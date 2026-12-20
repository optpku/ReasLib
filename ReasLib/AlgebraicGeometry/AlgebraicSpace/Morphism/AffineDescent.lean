/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Affine detection and affine descent

A morphism property of algebraic spaces over a scheme `S` may be tested on
base changes along morphisms from affine schemes, and may descend along
surjective morphisms of affine schemes over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism property of algebraic spaces over a scheme `S` is affine-local on the
target if a morphism has the property if and only if every base change along a
morphism from an affine scheme over `S` has the property. -/
class AffineLocalAtTarget {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S)) :
    Prop where
  /-- Detection by base change along morphisms from affine schemes. -/
  iff_forall_affine {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    P f ↔
      ∀ (Z : Over S) [AlgebraicGeometry.IsAffine Z.left] (g : ofOver Z ⟶ Y),
        P (pullback.snd f g)

namespace AffineLocalAtTarget

variable {S : Scheme.{u}} {P : MorphismProperty (AlgebraicSpace S)}

end AffineLocalAtTarget

namespace AffineDescendsAlong

variable {S : Scheme.{u}} {P Q : MorphismProperty (AlgebraicSpace S)}

end AffineDescendsAlong

end AlgebraicGeometry.AlgebraicSpace
