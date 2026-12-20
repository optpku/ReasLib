/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Regular morphisms of schemes

This file defines regular morphisms of schemes and records their component properties.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A scheme morphism is regular at `x` when it is flat at `x` and its residue-field
fibre is geometrically regular at the distinguished point `f.asFiber x`. -/
def RegularAt (f : X ⟶ Y) (x : X) : Prop :=
  f.flatAt x ∧
    IsGeometricallyRegularAt (f.fiberToSpecResidueField (f x)) (f.asFiber x)

namespace RegularAt

end RegularAt
end Scheme.Hom

/-- A scheme morphism is regular when it is flat and its fibres are geometrically regular
over their residue fields. -/
class Regular {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- A regular morphism is flat. -/
  flat : Flat f
  /-- Every fibre of a regular morphism is geometrically regular over the residue field. -/
  isGeometricallyRegular_fiber :
    ∀ y : Y, Scheme.Hom.IsGeometricallyRegular (f.fiberToSpecResidueField y)

namespace Regular

variable {X Y : Scheme.{u}}

end Regular

end AlgebraicGeometry
