/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

/-!
# Postcomposition of geometric points

`GeometricPoint.map` sends a geometric point of `X` to a geometric point
of `Y` by composing its map from the spectrum of an algebraically closed
field with a morphism `X ⟶ Y`. The image point uses the same source field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X Y : Scheme.{u}}

/-- Postcompose a geometric point with a morphism of schemes. -/
noncomputable def map (xbar : GeometricPoint X) (f : X ⟶ Y) : GeometricPoint Y where
  toFieldValuedPoint := xbar.toFieldValuedPoint.map f
  isAlgClosed := xbar.isAlgClosed

end AlgebraicGeometry.Scheme.GeometricPoint
