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

This file owns the unquotiented telescope index and diagram, the stage-inclusion API, and the
directed telescope and its canonical cocone.  Request descent is kept in a separate leaf.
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

/-- The unquotiented index of a directed stage diagram.  Unlike the ordered direct limit, it
retains the stage coordinate of every representative; this is the correct owner for telescopes
whose successive occurrences must remain distinct. -/
abbrev Index (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C) : Type (max d r) :=
  Σ a : δ, (D.obj a).index

/-- The preorder relation on the unquotiented telescope index. -/
def relation (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    (x y : Index D) : Prop :=
  ∃ h : x.1 ≤ y.1, D.index_map h x.2 ≤ y.2

/-- The object represented by one telescope index. -/
def obj (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C) (x : Index D) : C :=
  (D.obj x.1).diagram.obj (Opposite.op x.2)

/-- The transition map attached to one preorder comparison of telescope indices. -/
noncomputable def map (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    {x y : Index D} (h : relation D x y) : obj D y ⟶ obj D x :=
  let hstage := Classical.choose h
  let hindex := Classical.choose_spec h
  (D.obj y.1).diagram.map (Quiver.Hom.op (homOfLE hindex)) ≫
    (D.map hstage).restrictionIso.inv.app (Opposite.op x.2)

/-! The following stage-inclusion API is intentionally available before imposing directedness on
the diagram index.  The raw telescope preorder and its inverse-system diagram are already defined
at that level; directedness is only needed to package them as a `DirectedPreorderSystem`. -/

variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)

end Telescope

namespace Telescope

variable {δ : Type d} [Preorder δ] [IsDirectedOrder δ]
variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)

end Telescope

end DirectedPreorderSystem.StageDiagram

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
