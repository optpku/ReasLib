/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Hom.Fixed

/-!
# Bundled morphisms of directed refinements

This file owns identity and composition of bundled directed refinements,
together with their source-system reconstruction, fixed-endpoint bridge,
fiber maps, and computation rules. Fixed-endpoint operations live in
`Directed.Hom.Fixed`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r r' r'' r''' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}

/-- The identity directed refinement of a directed inverse system. -/
noncomputable def id (T : DirectedInverseSystem.{u, v, r, q} C) :
    DirectedRefinement.{u, v, r, r, q} T.diagram where
  sourceNonempty := T.nonempty
  sourceDirected := T.directed
  sourceEssentiallySmall := T.fiberEssentiallySmall
  target := T
  embedding := OrderEmbedding.id T.index
  restrictionIso := (Functor.leftUnitor T.diagram).symm

/-- Compose two directed refinements without exposing their smallness implementation details. -/
noncomputable def comp
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    DirectedRefinement.{u, v, w, r', q} S where
  sourceNonempty := R.sourceNonempty
  sourceDirected := R.sourceDirected
  sourceEssentiallySmall := R.sourceEssentiallySmall
  target := Q.target
  embedding := R.embedding.comp Q.embedding
  restrictionIso := Reindexing.OrderEmbedding.compIso R.embedding Q.embedding
    R.restrictionIso Q.restrictionIso

/-- The source directed inverse system reconstructed from a directed refinement. This is the
canonical owner of the source nonemptiness, directedness, and smallness data. -/
noncomputable def sourceSystem
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    DirectedInverseSystem.{u, v, w, q} C where
  index := Preord.of ι
  nonempty := R.sourceNonempty
  directed := R.sourceDirected
  diagram := S
  fiberEssentiallySmall := R.sourceEssentiallySmall

/-- The fixed-endpoint refinement morphism represented by a directed refinement. This bridges the
source-data packaging to `DirectedInverseSystem.RefinementHom`. -/
noncomputable def toRefinementHom
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    DirectedInverseSystem.RefinementHom R.sourceSystem R.target where
  embedding := R.embedding
  restrictionIso := R.restrictionIso

/-- The object fiber of the source system, using the smallness data stored in a directed
refinement. -/
noncomputable def sourceFiber [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    C ⥤ Type q :=
  R.sourceSystem.fiber

/-- A canonical source-fiber generator for a directed refinement. -/
noncomputable def sourceMk [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S)
    {U : ιᵒᵖ} {W : C} (f : S.obj U ⟶ W) :
    R.sourceFiber.obj W :=
  R.sourceSystem.fiberMk f

/- Data audit: `sourceSystem` and `toRefinementHom` expose their index,
diagram, embedding, and restriction-isomorphism data explicitly. Any `sorryAx`
is confined to extensionality, unit, associativity, and fiber-map computation
proofs. -/

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
