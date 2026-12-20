/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberSupportDimension.AmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAt

/-!
# One-step dévissages at ambient fibre points

This module packages a one-step dévissage with local-dimension and
distinguished-point conditions at an arbitrary point of the ambient fibre.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A one-step dévissage at an ambient point `x`, with its distinguished points and
local-dimension condition. The point `x` need not be supplied with a membership witness
for the fibre support. -/
structure OneStepDevissageAtAmbientPoint {S : Scheme.{u}} (X : Over S)
    (F : X.left.Modules) [LocallyOfFiniteType X.hom] [F.IsQuasicoherent]
    [F.IsFiniteType] (x : X.left) where
  /-- The underlying one-step dévissage over the image `X.hom x`. -/
  toOneStepDevissage : OneStepDevissage X F (X.hom x)
  /-- The fibre support has maximal local dimension at the ambient point `x`. -/
  maximalSupportDimension :
    ambientFiberSupportDimensionAt X.hom F x = fiberSupportDimension X.hom F (X.hom x)
  /-- The distinguished point of the auxiliary scheme. -/
  z : toOneStepDevissage.Z.left
  /-- The distinguished point of the smooth model. -/
  y : toOneStepDevissage.Y.left
  /-- The distinguished point of the auxiliary scheme maps to `x`. -/
  i_z : toOneStepDevissage.i.left z = x
  /-- The distinguished point of the auxiliary scheme maps to `y`. -/
  π_z : toOneStepDevissage.π.left z = y
  /-- The fibre over `y` consists only of `z`. -/
  distinguishedFiber : toOneStepDevissage.π.left ⁻¹' {y} = {z}
  /-- The distinguished point `y` lies over `X.hom x`. -/
  basePoint : toOneStepDevissage.Y.hom y = X.hom x
  /-- The residue-field extension `κ(y) / κ(X.hom x)` is purely transcendental. -/
  residueExtension :
    let Y := toOneStepDevissage.Y
    ((S.residueFieldCongr basePoint).inv ≫ Y.hom.residueFieldMap y).hom.IsPurelyTranscendental

namespace OneStepDevissageAtAmbientPoint

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}

/-- Construct an ambient-point one-step dévissage from its diagram, distinguished
points, and defining properties. -/
def ofDiagram
    (toOneStepDevissage : OneStepDevissage X F (X.hom x))
    (maximalSupportDimension :
      ambientFiberSupportDimensionAt X.hom F x = fiberSupportDimension X.hom F (X.hom x))
    (z : toOneStepDevissage.Z.left) (y : toOneStepDevissage.Y.left)
    (i_z : toOneStepDevissage.i.left z = x)
    (π_z : toOneStepDevissage.π.left z = y)
    (distinguishedFiber : toOneStepDevissage.π.left ⁻¹' {y} = {z})
    (basePoint : toOneStepDevissage.Y.hom y = X.hom x)
    (residueExtension :
      let Y := toOneStepDevissage.Y
      ((S.residueFieldCongr basePoint).inv ≫
        Y.hom.residueFieldMap y).hom.IsPurelyTranscendental) :
    OneStepDevissageAtAmbientPoint X F x where
  toOneStepDevissage := toOneStepDevissage
  maximalSupportDimension := maximalSupportDimension
  z := z
  y := y
  i_z := i_z
  π_z := π_z
  distinguishedFiber := distinguishedFiber
  basePoint := basePoint
  residueExtension := residueExtension

end OneStepDevissageAtAmbientPoint

end AlgebraicGeometry.Scheme.Modules
