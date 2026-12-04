/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.CostructuredArrow
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Construction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# The pointwise diagram for right Kan base change

For functors `F : X ⥤ᵇ S` and `G : Y ⥤ᵇ S` over a common base and a functor
`P : Y.objᵒᵖ ⥤ A`, `originalDiagram x` is the diagram whose limit computes the
pointwise right Kan extension of `P` along `G.op` at `op (F.obj x)`, when the
limit exists. Its indexing objects correspond to arrows `G.obj y ⟶ F.obj x` in
`S.obj`. The diagram projects to `Y.objᵒᵖ` and then applies `P`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped BasedFunctor
noncomputable section
universe u v uX vX uY vY uS vS uA vA
namespace CategoryTheory.BasedCategory.PseudoPullback.RightKanBaseChange
variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)
variable [Functor.IsFibered.InGroupoids X.p] [Functor.IsFibered.InGroupoids S.p]
open BasedCategory.PseudoPullback

variable {A : Type uA} [Category.{vA} A]
variable (P : Y.objᵒᵖ ⥤ A)
abbrev originalDiagram (x : X.obj) :=
  StructuredArrow.proj (op (F.obj x)) G.toFunctor.op ⋙ P

variable [∀ P : Y.objᵒᵖ ⥤ A, G.toFunctor.op.HasPointwiseRightKanExtension P]

end CategoryTheory.BasedCategory.PseudoPullback.RightKanBaseChange
