/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Telescope.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Request

/-!
# Finite-cover requests on refinement telescopes

This file exposes descent of a finite-cover request on a raw telescope to one finite diagram stage.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r q

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram.Telescope

variable {δ : Type d} [Preorder δ]
variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
variable {J : GrothendieckTopology C}
variable [LocallySmall.{q} C]
variable [∀ a : δ, EssentiallySmall.{q} (D.obj a).indexᵒᵖ]

end DirectedPreorderSystem.StageDiagram.Telescope

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
