/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Gorenstein morphisms of schemes

This file defines Gorensteinness at a point of a scheme morphism and the
corresponding global morphism property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A scheme morphism is Gorenstein at `x` when it is flat at `x` and the local
ring of the fibre at the distinguished point is Gorenstein. -/
def gorensteinAt (f : X ⟶ Y) (x : X) : Prop :=
  f.flatAt x ∧ IsGorensteinLocalRing (fiberStalkAt f x)

end Scheme.Hom

/-- A scheme morphism is Gorenstein when it is flat and every fibre is a
Gorenstein scheme. -/
class Gorenstein {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop extends Flat f where
  /-- Every fibre of a Gorenstein morphism is a Gorenstein scheme. -/
  fiberGorenstein (y : Y) : Scheme.Gorenstein (f.fiber y)

/-- The morphism property of being Gorenstein. -/
abbrev gorensteinProperty : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ Gorenstein f

namespace Gorenstein

variable {X Y : Scheme.{u}}

attribute [instance] AlgebraicGeometry.Gorenstein.fiberGorenstein

end Gorenstein

end AlgebraicGeometry
