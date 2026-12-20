/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Presheaf.Cech
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyCategory
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian

/-!
# Čech cohomology under presheaf-target hypercovering refinements

This leaf constructs the Čech complex and cohomology of a presheaf-target hypercovering and the
contravariant action of augmentation-preserving refinements.  Homotopic refinements induce the
same cohomology map, so the action descends to the refinement category.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open AlgebraicTopology Limits Opposite

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

/-- The contravariant sections functor obtained by mapping a presheaf to its free abelian
sheafification and then taking morphisms into `I`. -/
abbrev sectionsFunctor (I : Sheaf J AddCommGrpCat.{max w v}) :
    (Cᵒᵖ ⥤ Type (max w v))ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
  J.freeAbelianSheafFunctor.op ⋙ preadditiveYoneda.obj I

/-- The sections construction as a functor of the coefficient sheaf. -/
abbrev sectionsInCoefficients :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      ((Cᵒᵖ ⥤ Type (max w v))ᵒᵖ ⥤ AddCommGrpCat.{max u v w}) :=
  preadditiveYoneda ⋙
    (Functor.whiskeringLeft (Cᵒᵖ ⥤ Type (max w v))ᵒᵖ
      (Sheaf J AddCommGrpCat.{max w v})ᵒᵖ
      AddCommGrpCat.{max u v w}).obj J.freeAbelianSheafFunctor.op

namespace RawRefinementDiagram

end RawRefinementDiagram

end CategoryTheory.HypercoveringOf.Cech
