/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic

/-!
# Telescopes of refinement-stage diagrams

The telescope compares representatives by moving the first index to the
second stage. Its transition maps use the chosen comparison.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram

namespace Telescope

variable {δ : Type d} [Preorder δ]

/-- The preorder relation on the unquotiented telescope index. -/
def relation (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    (x y : Representative D) : Prop :=
  ∃ h : x.1 ≤ y.1, D.index_map h x.2 ≤ y.2

/-- The transition map attached to one preorder comparison of telescope indices. -/
noncomputable def map (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    {x y : Representative D} (h : relation D x y) : representativeObj D y ⟶ representativeObj D x :=
  let hstage := Classical.choose h
  let hindex := Classical.choose_spec h
  (D.obj y.1).diagram.map (Quiver.Hom.op (homOfLE hindex)) ≫
    (D.map hstage).restrictionIso.inv.app (Opposite.op x.2)

end Telescope

end DirectedPreorderSystem.StageDiagram

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
