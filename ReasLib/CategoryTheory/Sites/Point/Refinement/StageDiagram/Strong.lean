/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Request

/-!
# Strong refinement-stage diagrams

This file adds the nonemptiness and essential-smallness data needed by fiber and point
constructions, together with strong cocones and the forgetful bridges to the lower layer.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v d r r' q

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedInverseSystem

/-- A strong wrapper around a lower stage diagram.  It adds exactly the nonemptiness and
smallness data needed by fiber and point constructions, while leaving the lower diagram as the
single direct-limit owner. -/
structure StageDiagram (δ : Type d) [Preorder δ]
    (C : Type u) [Category.{v} C] where
  /-- The lower direct-union diagram. -/
  lower : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C
  /-- Each stage index is nonempty. -/
  nonempty : ∀ a : δ, Nonempty (lower.obj a).index
  /-- Each stage index is essentially small in the chosen fiber universe. -/
  fiberEssentiallySmall : ∀ a : δ, EssentiallySmall.{q} (lower.obj a).indexᵒᵖ

namespace StageDiagram

variable {δ : Type d} [Preorder δ]
variable (D : StageDiagram.{u, v, d, r, q} δ C)

/-- The directed inverse system at one stage of a strong diagram. -/
noncomputable def obj (a : δ) : DirectedInverseSystem.{u, v, r, q} C where
  index := (D.lower.obj a).index
  nonempty := D.nonempty a
  directed := (D.lower.obj a).directed
  diagram := (D.lower.obj a).diagram
  fiberEssentiallySmall := D.fiberEssentiallySmall a

/-- The refinement morphism induced by one lower diagram comparison. -/
noncomputable def map {a b : δ} (hab : a ≤ b) :
    RefinementHom (D.obj a) (D.obj b) where
  embedding := (D.lower.map hab).embedding
  restrictionIso := (D.lower.map hab).restrictionIso

namespace map

end map

/-- A compatible cocone of refinement morphisms out of a stage diagram.  Its vertex index may
live in a universe different from the component indices. -/
structure Cocone (D : StageDiagram.{u, v, d, r, q} δ C) where
  /-- The directed inverse system receiving all stage refinements. -/
  vertex : DirectedInverseSystem.{u, v, r', q} C
  /-- The refinement morphism from each stage into the cocone vertex. -/
  leg : ∀ a : δ, RefinementHom (D.obj a) vertex
  /-- Each leg agrees with the composite along every stage transition. -/
  leg_comp : ∀ {a b : δ} (hab : a ≤ b),
    (D.map hab).comp (leg b) = leg a

/-- The lower direct-union diagram is the canonical owner for the strong wrapper. -/
abbrev toPreorder :
    DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C :=
  D.lower

end StageDiagram

namespace StageDiagram.Cocone

variable {δ : Type d} [Preorder δ]
variable {D : DirectedInverseSystem.StageDiagram.{u, v, d, r, q} δ C}
variable {J : GrothendieckTopology C}

section Requests

variable [LocallySmall.{q} C]

namespace mapRequest

end mapRequest

end Requests

namespace toPreorder

/-- The lower cocone vertex obtained by forgetting strong fields. -/
noncomputable def vertex (Q : DirectedInverseSystem.StageDiagram.Cocone D) :
    DirectedPreorderSystem.{u, v, r'} C where
  index := Q.vertex.index
  directed := Q.vertex.directed
  diagram := Q.vertex.diagram

/-- One lower cocone leg obtained by forgetting strong fields. -/
noncomputable def leg
    (Q : DirectedInverseSystem.StageDiagram.Cocone D) (a : δ) :
    OrderedRefinement (D.toPreorder.obj a).diagram (vertex Q).diagram where
  embedding := (Q.leg a).embedding
  restrictionIso := (Q.leg a).restrictionIso

end toPreorder

end StageDiagram.Cocone

end DirectedInverseSystem

namespace DirectedPreorderSystem.StageDiagram

variable {δ : Type d} [Preorder δ]
variable (D : DirectedPreorderSystem.StageDiagram.{u, v, d, r} δ C)

/-- Upgrade a lower stage diagram when every stage has the nonemptiness and smallness data needed
by fiber and point constructions.  The direct-union layer itself does not require these inputs. -/
noncomputable def toDirected
    (h_nonempty : ∀ a : δ, Nonempty (D.obj a).index)
    [∀ a : δ, EssentiallySmall.{q} (D.obj a).indexᵒᵖ] :
    DirectedInverseSystem.StageDiagram.{u, v, d, r, q} δ C where
  lower := D
  nonempty := h_nonempty
  fiberEssentiallySmall := fun _ => inferInstance

end DirectedPreorderSystem.StageDiagram

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
