/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Normal morphisms of schemes

This file defines normality at a point of a scheme morphism and the corresponding
global morphism property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A scheme morphism is normal at `x` when it is flat at `x` and its residue-field
fibre is geometrically normal at the distinguished point `f.asFiber x`. -/
def NormalAt (f : X ⟶ Y) (x : X) : Prop :=
  f.flatAt x ∧
    SchemeOverField.geometricallyNormalAt
      (Over.mk (f.fiberToSpecResidueField (f x))) (f.asFiber x)

namespace NormalAt

end NormalAt
end Scheme.Hom

/-- A scheme morphism is normal when it is normal at every point of its source. -/
class Normal {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- A normal morphism is normal at each source point. -/
  normalAt : ∀ x : X, f.NormalAt x

namespace Normal

variable {X Y : Scheme.{u}}

end Normal
end AlgebraicGeometry
