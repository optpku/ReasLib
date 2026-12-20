/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Nonconstant morphisms of schemes

`AlgebraicGeometry.Scheme.Hom.IsNonconstant` expresses that the image of the
underlying map on points contains at least two distinct points.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A scheme morphism is nonconstant when two source points have distinct images. -/
def IsNonconstant {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ x y : X, f x ≠ f y

end AlgebraicGeometry.Scheme.Hom
