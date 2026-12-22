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

The transition map uses a common later stage to compare two representatives
of the ordered direct limit.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram.Descent

variable {δ : Type d} [Preorder δ] [IsDirectedOrder δ]

/-- A transition between two representatives, computed at a common later stage. -/
noncomputable def map_at (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)
    (x y : Representative D) {c : δ} (hxc : x.1 ≤ c) (hyc : y.1 ≤ c)
    (hle : D.index_map hxc x.2 ≤ D.index_map hyc y.2) :
    representativeObj D y ⟶ representativeObj D x :=
  (D.map hyc).restrictionIso.hom.app (Opposite.op y.2) ≫
    (D.obj c).diagram.map (Quiver.Hom.op (homOfLE hle)) ≫
      (D.map hxc).restrictionIso.inv.app (Opposite.op x.2)

end DirectedPreorderSystem.StageDiagram.Descent

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
