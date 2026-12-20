/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Sectionwise pullbacks of structure sheaves

For a commutative square of schemes, each open in the target corner gives a square of
rings of sections on its inverse images. The map `sectionMap` uses commutativity to
identify the inverse images obtained by following the two paths around the square.

The predicate `IsStructureSheafPullback` requires each such square of rings to be a
pullback. Thus sections on the target open correspond to pairs of sections on the
two adjacent inverse images that agree on the inverse image in the source corner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout

variable {X X' Y Y' : Scheme.{u}} {i : X ⟶ X'} {f : X ⟶ Y}
  {f' : X' ⟶ Y'} {g : Y ⟶ Y'}

/-- The map on section rings along the lower horizontal morphism in a commutative
square of schemes, with its codomain transported to the iterated inverse-image open. -/
def sectionMap (sq : CommSq i f f' g) (U : Y'.Opens) :
    Γ(Y, g ⁻¹ᵁ U) ⟶ Γ(X, i ⁻¹ᵁ (f' ⁻¹ᵁ U)) :=
  f.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ (f' ⁻¹ᵁ U))
    (congrArg (fun h : X ⟶ Y' ↦ h ⁻¹ᵁ U) sq.w).le

/-- A commutative square of schemes realizes the structure sheaf on its lower-right
corner as the sectionwise pullback of the other three structure sheaves. -/
def IsStructureSheafPullback (sq : CommSq i f f' g) : Prop :=
  ∀ U : Y'.Opens,
    IsPullback (g.app U) (f'.app U) (sectionMap sq U) (i.app (f' ⁻¹ᵁ U))

namespace IsStructureSheafPullback

end IsStructureSheafPullback

end AlgebraicGeometry.Scheme.Pushout
