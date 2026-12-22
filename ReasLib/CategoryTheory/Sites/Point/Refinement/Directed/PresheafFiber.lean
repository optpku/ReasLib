/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.EssentiallySmall
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.PresheafFiber
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Hom

/-!
# Presheaf-fiber maps of directed refinements

This file owns presheaf fibers and their maps for fixed-endpoint and bundled
directed refinements. The underlying object-fiber maps remain in `Hom` so
request transport can use that lower layer without importing cofiltered
presheaf support.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r r' r'' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedInverseSystem.RefinementHom

variable {C : Type u} [Category.{v} C]
variable {X : DirectedInverseSystem.{u, v, r, q} C}
variable {Y : DirectedInverseSystem.{u, v, r', q} C}
variable {Z : DirectedInverseSystem.{u, v, r'', q} C}

end DirectedInverseSystem.RefinementHom

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}

/-- The raw presheaf fiber of the source system, using the directed data
stored in a refinement. -/
noncomputable def sourcePresheafFiber [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    (Cᵒᵖ ⥤ Type q) ⥤ Type q :=
  R.sourceSystem.presheafFiber

/-- The raw presheaf fiber of the target system of a directed refinement. -/
noncomputable def targetPresheafFiber [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    (Cᵒᵖ ⥤ Type q) ⥤ Type q :=
  R.target.presheafFiber

/- Data audit: both presheaf-fiber maps inherit their non-Prop data from the
neutral ordered-refinement owner; any `sorryAx` is confined to naturality
proof fields. -/

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
