/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.System
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Separation
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Hom

/-!
# Initial finite-cover refinement stages

This leaf owns the canonical neutral stage whose target is the original
directed preorder diagram and whose refinement is the identity.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace RefinementStage

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι] [IsDirected ι (· ≤ ·)]
variable {J : GrothendieckTopology C}
variable (S : ιᵒᵖ ⥤ C)
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]

/-- The canonical initial refinement stage on a directed preorder diagram. -/
noncomputable def base : RefinementStage.{u, v, q, r, r} S where
  target := Target.of (DirectedPreorderSystem.ofDiagram S)
  refinement := OrderedRefinement.id S

namespace base

/-- The target of the initial refinement stage is the original diagram
packaged as a saturation target. -/
@[simp]
theorem target :
    (base S).target = Target.of (DirectedPreorderSystem.ofDiagram S) := rfl

/-- The directed preorder system of the initial refinement stage is the one
canonically associated to the original diagram. -/
@[simp]
theorem system :
    (base S).system = DirectedPreorderSystem.ofDiagram S := rfl

/-- The diagram of the initial refinement stage is the original diagram. -/
@[simp]
theorem diagram : (base S).diagram = S := rfl

/-- The refinement carried by the initial stage is the identity refinement. -/
@[simp]
theorem toRefinement :
    (base S).toRefinement = OrderedRefinement.id S := rfl

end base

namespace baseTo

/-- The identity source refinement factors the refinement carried by any
finite-cover refinement stage. -/
theorem factorization (A : RefinementStage.{u, v, q, r, r'} S) :
    IsFactorization (base S).toRefinement A.toRefinement A.toRefinement := by
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  apply Iso.ext
  apply NatTrans.ext
  funext i
  change A.restrictionIso.hom.app i = 𝟙 _ ≫ (A.restrictionIso.hom.app i ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id]

end baseTo

/-- The canonical compatible morphism from the initial refinement stage to an
arbitrary finite-cover refinement stage. -/
noncomputable def baseTo (A : RefinementStage.{u, v, q, r, r'} S) :
    RefinementStage.Hom (base S) A where
  refinement := A.toRefinement
  factorization := baseTo.factorization S A

namespace baseTo

/-- The ordered refinement underlying the canonical base morphism is the
refinement carried by its target stage. -/
@[simp]
theorem toRefinement (A : RefinementStage.{u, v, q, r, r'} S) :
    (baseTo S A).toRefinement = A.toRefinement := rfl

end baseTo

/- The non-proposition data of `base` are explicit; any `sorryAx` inherited by
the target is confined to packaged proof fields. -/

end RefinementStage
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
