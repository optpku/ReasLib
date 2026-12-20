/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Category

/-!
# Morphisms of finite-cover refinement stages

This leaf owns compatible refinements between finite-cover refinement stages,
their request-transport API, and the bridge to source-free target morphisms.
Identity, composition, and category structure are layered separately.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' r'' w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}

namespace RefinementStage

variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]

/-- A morphism of finite-cover refinement stages is a further refinement compatible with their
refinements from the original system. -/
structure Hom
    (A : RefinementStage.{u, v, q, r, r'} S)
    (B : RefinementStage.{u, v, q, r, r''} S) where
  /-- The ordered refinement between the two target systems. -/
  refinement : OrderedRefinement A.diagram B.diagram
  /-- The target refinement factors through the source refinement. -/
  factorization : IsFactorization A.toRefinement refinement B.toRefinement

namespace Hom

variable {A : RefinementStage.{u, v, q, r, r'} S}
variable {B : RefinementStage.{u, v, q, r, r''} S}

/-- The ordered refinement carried by a refinement-stage morphism. -/
abbrev toRefinement (f : Hom A B) : OrderedRefinement A.diagram B.diagram :=
  f.refinement

namespace mapRequest

end mapRequest

/-- Forget the common-source factorization condition from a refinement-stage morphism, retaining
the underlying source-free target refinement. -/
noncomputable def toTarget (f : Hom A B) : Target.Hom A.target B.target where
  refinement := f.toRefinement

namespace toTarget

end toTarget
end Hom
end RefinementStage

end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
