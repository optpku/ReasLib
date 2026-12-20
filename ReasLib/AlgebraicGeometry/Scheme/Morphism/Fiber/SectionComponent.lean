/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.Connected.Basic

/-!
# Fibre components selected by a section

This module defines the point of a scheme-theoretic fibre selected by a section,
the connected component containing that point, and the union of these components.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Section

/-- The point of the scheme-theoretic fibre over `y` selected by a section. -/
def fiberPoint {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (y : Y) : f.fiber y :=
  (f.fiberHomeo y).symm ⟨s y, by
    change f (s y) = y
    rw [← Scheme.Hom.comp_apply, hs]
    rfl⟩

/-- The image in `X` of the connected component containing the point selected
by a section in the fibre over `y`. -/
def fiberComponent {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (y : Y) : Set X :=
  f.fiberι y '' connectedComponent (fiberPoint f s hs y)

/-- The union in `X` of the connected fibre components selected by a section. -/
def componentLocus {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) : Set X :=
  ⋃ y : Y, fiberComponent f s hs y

end AlgebraicGeometry.Scheme.Hom.Section
