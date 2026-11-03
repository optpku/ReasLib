/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic
public import ReasLib.Order.DirectLimit

/-!
# Direct-limit indices for refinement-stage diagrams

This file constructs the ordered direct limit of the stage indices and exposes its canonical
inclusions and comparison API.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram

variable {δ : Type d} [Preorder δ]
variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)

variable [IsDirectedOrder δ]

end DirectedPreorderSystem.StageDiagram

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
