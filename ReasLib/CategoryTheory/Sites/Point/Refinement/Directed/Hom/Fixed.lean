/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.Fiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Basic

/-!
# Fixed-endpoint morphisms of directed inverse systems

This file owns identity, composition, ordered and bundled bridges, and
object-fiber maps for refinement morphisms with fixed directed-system
endpoints.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v r r' r'' r''' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedInverseSystem

variable {C : Type u} [Category.{v} C]
variable {X : DirectedInverseSystem.{u, v, r, q} C}
variable {Y : DirectedInverseSystem.{u, v, r', q} C}
variable {Z : DirectedInverseSystem.{u, v, r'', q} C}
variable {W : DirectedInverseSystem.{u, v, r''', q} C}

namespace RefinementHom

/-- The identity refinement morphism of a directed inverse system. -/
noncomputable def id (X : DirectedInverseSystem.{u, v, r, q} C) :
    RefinementHom X X where
  embedding := OrderEmbedding.id X.index
  restrictionIso := Reindexing.OrderEmbedding.idIso X.diagram

/-- Composition of fixed-endpoint refinement morphisms. -/
noncomputable def comp (f : RefinementHom X Y) (g : RefinementHom Y Z) :
    RefinementHom X Z where
  embedding := f.embedding.comp g.embedding
  restrictionIso := Reindexing.OrderEmbedding.compIso f.embedding g.embedding
    f.restrictionIso g.restrictionIso

/-- Forget the directed-system endpoints of a fixed-endpoint refinement morphism, retaining the
pure order-embedding refinement data. -/
noncomputable def toOrdered (f : RefinementHom X Y) :
    OrderedRefinement X.diagram Y.diagram where
  embedding := f.embedding
  restrictionIso := f.restrictionIso

/-- Package an ordered refinement between the diagrams of two directed inverse
systems as a fixed-endpoint refinement morphism. -/
noncomputable def ofOrdered (R : OrderedRefinement X.diagram Y.diagram) :
    RefinementHom X Y where
  embedding := R.embedding
  restrictionIso := R.restrictionIso

/-- A fixed-endpoint refinement morphism gives the bundled directed-refinement interface. -/
noncomputable def toDirected (f : RefinementHom X Y) :
    DirectedRefinement.{u, v, r, r', q} X.diagram where
  sourceNonempty := X.nonempty
  sourceDirected := X.directed
  sourceEssentiallySmall := X.fiberEssentiallySmall
  target := Y
  embedding := f.embedding
  restrictionIso := f.restrictionIso

end RefinementHom

end DirectedInverseSystem

/- Data audit: `toOrdered` exposes its embedding and restriction-isomorphism
data explicitly; proof debt is confined to the theorem API. -/

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
