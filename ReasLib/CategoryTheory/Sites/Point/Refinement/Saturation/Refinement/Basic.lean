/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Basic

/-!
# Unseparated finite-cover refinement stages

This leaf owns the object-level data and semantic API for compatible
refinements with finite-cover lifting. Morphisms and category structure are
layered separately.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}

/-- A finite-cover refinement stage over an inverse system.  Unlike
`SeparatingStage`, this canonical core does not select a presheaf or a pair of
elements to keep distinct. -/
structure RefinementStage
    (S : ιᵒᵖ ⥤ C) [LocallySmall.{q} C]
    [EssentiallySmall.{q} ιᵒᵖ]
    [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)] where
  /-- The directed target system together with its fiber support. -/
  target : Target.{u, v, q, r'} C
  /-- The canonical ordered refinement from the original inverse system. -/
  refinement : OrderedRefinement S target.diagram

namespace RefinementStage

variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]

/-- The directed preorder system carried by a finite-cover refinement stage. -/
abbrev system (A : RefinementStage.{u, v, q, r, r'} S) :
    DirectedPreorderSystem.{u, v, r'} C :=
  A.target.system

/-- The index preorder of a finite-cover refinement stage. -/
abbrev index (A : RefinementStage.{u, v, q, r, r'} S) : Type r' :=
  A.system.index

/-- The inverse-system diagram of a finite-cover refinement stage. -/
abbrev diagram (A : RefinementStage.{u, v, q, r, r'} S) : A.indexᵒᵖ ⥤ C :=
  A.system.diagram

/-- The ordered refinement from the original system to a finite-cover refinement stage. -/
abbrev toRefinement (A : RefinementStage.{u, v, q, r, r'} S) :
    OrderedRefinement S A.diagram :=
  A.refinement

/-- The order embedding carried by a finite-cover refinement stage. -/
abbrev embedding (A : RefinementStage.{u, v, q, r, r'} S) : ι ↪o A.index :=
  A.toRefinement.embedding

/-- The restriction isomorphism carried by a finite-cover refinement stage. -/
abbrev restrictionIso (A : RefinementStage.{u, v, q, r, r'} S) :
    S ≅ (A.embedding.toOrderHom.toFunctor).op ⋙ A.diagram :=
  A.toRefinement.restrictionIso

namespace mapRequest

end mapRequest

end RefinementStage

end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
