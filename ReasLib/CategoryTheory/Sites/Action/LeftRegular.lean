/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Concrete

/-!
# Left-regular actions

This module owns the elementary left-regular action constructions used by action sites.  It is
independent of Grothendieck topologies and points, so both site and topos APIs can depend on it
without introducing an upward dependency.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Action

noncomputable section

variable (G : Type u) [Monoid G]

/-- The orbit of a point in a `G`-action, parametrized by the left-regular `G`-action. -/
def leftRegularOrbit {X : Action (Type u) G} (x : X.V) : G → X.V :=
  fun g ↦ X.ρ g x

/-- The raw right-translation operation on functions `G → S`. -/
def rightTranslation (S : Type v) (g : G) (psi : G → S) : G → S :=
  fun x ↦ psi (x * g)

end

end Action
