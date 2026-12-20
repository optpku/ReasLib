/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction

/-!
# Points of a restricted groupoid scheme

This module identifies the groupoid of points of a restricted groupoid scheme with the induced
category obtained by restricting the original point groupoid along the object map.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The object map on `T`-points induced by the morphism `g : U' ⟶ G.U`. -/
def restrictionObjectMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    (T ⟶ U') → G.groupoidPoints T :=
  fun x ↦ x ≫ g

end AlgebraicGeometry.GroupoidScheme

