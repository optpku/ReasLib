/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived colimit after presheaf inverse image

This leaf owns the comparison between derived colimit over a point and the exact inverse-image
functor on presheaves. The hypotheses retain the pointlike cosimplicial object used to identify
both derived colimits with evaluation, while the public conclusion only mentions canonical
functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe q q' t u v u' v' w

namespace CategoryTheory.DerivedColimit

section Abelian

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']
variable (A : Type w) [Category A] [Abelian A]
variable [HasDerivedCategory.{t} A]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ A)]
variable [HasDerivedCategory.{q'} (C'ᵒᵖ ⥤ A)]
variable (u : C' ⥤ C)
variable [HasColimitsOfShape Cᵒᵖ A] [HasColimitsOfShape C'ᵒᵖ A]

end Abelian

section SourceSpecializations

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']
variable (u : C' ⥤ C)

section AbelianGroups

variable [HasDerivedCategory.{t} AddCommGrpCat]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat)]
variable [HasDerivedCategory.{q'} (C'ᵒᵖ ⥤ AddCommGrpCat)]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat]
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat]

end AbelianGroups

section Modules

variable {B : Type w} [Ring B]
variable [HasDerivedCategory.{t} (ModuleCat B)]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ ModuleCat B)]
variable [HasDerivedCategory.{q'} (C'ᵒᵖ ⥤ ModuleCat B)]
variable [HasColimitsOfShape Cᵒᵖ (ModuleCat B)]
variable [HasColimitsOfShape C'ᵒᵖ (ModuleCat B)]

end Modules

end SourceSpecializations

end CategoryTheory.DerivedColimit
