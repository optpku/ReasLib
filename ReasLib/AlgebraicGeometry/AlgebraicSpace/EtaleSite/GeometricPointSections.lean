/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange

/-!
# Geometric-point stalks and global sections

The stalk functor at a geometric point of an algebraic space is naturally isomorphic
to geometric inverse image followed by global sections on its source-field spectrum.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.GrothendieckTopology.Point
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (xbar : GeometricPoint X)

/-- The identity geometric point of the source-field spectrum of a geometric point. -/
def idGeometricPoint : GeometricPoint (ofOver xbar.overObj) where
  K := xbar.K
  field := xbar.field
  structureHom := xbar.structureHom
  hom := 𝟙 (ofOver xbar.overObj)
  isAlgClosed := xbar.isAlgClosed

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
