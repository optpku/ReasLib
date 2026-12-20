/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks of dependent-function sheaves

This module exposes the evaluation map from the stalk of the sheaf of dependent functions to a
fiber.  The sheaf `TopCat.sheafToTypes` remains the data owner; the constructions here are its
stalkwise evaluation API.  Mathlib's `TopCat.stalkToFiber` is the more general construction for
local-predicate subsheaves, but its sections are subtype-valued and are not definitionally the
sections of `sheafToTypes`; this file is the direct all-functions specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat

variable {X : TopCat.{u}} (A : X → Type u) (x : X)

/-- Evaluation at `x` on sections over one open neighborhood of `x`. -/
def dependentFunctionStalkToFiberLeg (U : (OpenNhds x)ᵒᵖ) :
    ((OpenNhds.inclusion x).op ⋙ (X.sheafToTypes A).presheaf).obj U ⟶ A x :=
  ↾fun f ↦ f ⟨x, (unop U).2⟩

end TopCat
