/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic
public import ReasLib.Order.DirectLimit

/-!
# Descent of refinement-stage diagrams to a direct-limit index

This file contains the quotient-representative implementation that descends the stage diagrams to
the ordered direct-limit index.  Downstream code should normally use the public colimit facade
rather than these witness-level definitions.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram.Descent

variable {δ : Type d} [Preorder δ] [IsDirectedOrder δ]

/-- A representative of a point in the ordered direct limit, before descending the diagrams. -/
abbrev Raw (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C) : Type (max d r) :=
  Σ a : δ, (D.obj a).index

/-- The object of the descended diagram represented by one stage index. -/
def stalk (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C) (x : Raw D) : C :=
  (D.obj x.1).diagram.obj (Opposite.op x.2)

/-- A transition between two representatives, computed at a common later stage. -/
noncomputable def map_at (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    (x y : Raw D) {c : δ} (hxc : x.1 ≤ c) (hyc : y.1 ≤ c)
    (hle : D.index_map hxc x.2 ≤ D.index_map hyc y.2) :
    stalk D y ⟶ stalk D x :=
  (D.map hyc).restrictionIso.hom.app (Opposite.op y.2) ≫
    (D.obj c).diagram.map (Quiver.Hom.op (homOfLE hle)) ≫
      (D.map hxc).restrictionIso.inv.app (Opposite.op x.2)

end DirectedPreorderSystem.StageDiagram.Descent

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
