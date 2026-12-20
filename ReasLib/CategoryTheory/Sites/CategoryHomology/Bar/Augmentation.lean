/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar
public import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmentation of the category-homology bar complex

The composable-arrow bar construction has a canonical augmentation to the colimit of its
coefficient presheaf.  This leaf keeps the two directions of the degree-zero comparison explicit:
the forward map is induced by the chain augmentation, while the inverse is induced by the
colimit cocone of degree-zero homology classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology

noncomputable section

universe u v u' v' w

namespace CategoryTheory.CategoryHomology.Bar

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

section Colimit

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]

end Colimit

section ChangeOfIndex

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u' v', w}]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]

/-- The colimit map induced by a functor of indexing categories and a compatible coefficient
morphism. -/
@[stacks 08PH "colimit map induced by an indexing functor"]
def colimitMap (u : C' ⥤ C)
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {F' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : F' ⟶ u.op ⋙ F) :
    (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).obj F' ⟶
      (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).obj F :=
  (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).map t ≫
    colimit.pre F u.op

end ChangeOfIndex

end CategoryTheory.CategoryHomology.Bar
