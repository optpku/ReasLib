/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.DirectLimit.Descent

/-!
# The descended direct-limit cocone of a refinement-stage diagram

This file exposes the public descended system, its stage inclusions, and the resulting lower
refinement cocone.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram

variable {δ : Type d} [Preorder δ] [IsDirectedOrder δ]
variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)

end DirectedPreorderSystem.StageDiagram

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
