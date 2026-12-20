/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Étale lifting of geometric points of algebraic spaces

An étale morphism of algebraic spaces lifts a geometric point of the target to a
geometric point of the source with the same source field, lying over a prescribed
point of the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

/-- Reconstruct a geometric point of `U` from a morphism out of the source spectrum of `xbar`,
reusing the source field and structure morphism of `xbar`. -/
def ofHom {S : Scheme.{u}} {X U : AlgebraicSpace S} (xbar : GeometricPoint X)
    (h : ofOver xbar.overObj ⟶ U) : GeometricPoint U where
  K := xbar.K
  field := xbar.field
  structureHom := xbar.structureHom
  hom := h
  isAlgClosed := xbar.isAlgClosed

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
