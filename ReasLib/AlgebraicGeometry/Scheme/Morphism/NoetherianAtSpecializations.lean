/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.RingTheory.RingHom.FaithfullyFlat.Noetherian

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- A scheme morphism has `NoetherianAtSpecializations` when every target point
specializing from an image point has a Noetherian stalk. -/
def NoetherianAtSpecializations : MorphismProperty Scheme.{u} :=
  fun _ Y f ↦ ∀ (x : _) (y : Y), f x ⤳ y → IsNoetherianRing (Y.presheaf.stalk y)

namespace NoetherianAtSpecializations

end NoetherianAtSpecializations

end AlgebraicGeometry
