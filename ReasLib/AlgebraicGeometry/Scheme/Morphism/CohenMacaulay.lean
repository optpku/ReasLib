/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Cohen--Macaulay morphisms of schemes

This file defines Cohen--Macaulayness at a point of a scheme morphism and the
corresponding global morphism property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A scheme morphism is Cohen--Macaulay at `x` when it is flat at `x` and the
local ring of the fibre at the distinguished point is Cohen--Macaulay. -/
def CohenMacaulayAt (f : X ⟶ Y) (x : X) : Prop :=
  f.flatAt x ∧ CohenMacaulayRing (fiberStalkAt f x)

namespace CohenMacaulayAt

end CohenMacaulayAt

end Scheme.Hom

/-- A scheme morphism is Cohen--Macaulay when it is Cohen--Macaulay at every
point of its source. -/
class CohenMacaulay {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  pointwise : ∀ x : X, f.CohenMacaulayAt x

/-- The morphism property of being Cohen--Macaulay. -/
abbrev cohenMacaulayProperty : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ CohenMacaulay f

namespace CohenMacaulay

variable {X Y : Scheme.{u}}

end CohenMacaulay

end AlgebraicGeometry
