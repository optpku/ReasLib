/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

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
