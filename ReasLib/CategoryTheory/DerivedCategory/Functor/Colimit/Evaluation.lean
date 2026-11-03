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
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived colimit and cosimplicial evaluation

Evaluation on a cosimplicial object with pointlike mapping spaces computes the derived colimit
of a degree-zero presheaf with values in an abelian category, naturally in the presheaf.
The comparison specializes to presheaves of abelian groups and modules over a ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped CategoryTheory Simplicial

noncomputable section

universe q q' u v w

namespace CategoryTheory.DerivedColimit

section Generic

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]
variable [HasColimitsOfShape Cᵒᵖ A]
variable [HasDerivedCategory.{q'} A]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ A)]

end Generic

section AbelianGroups

variable {C : Type u} [Category.{v} C]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat]
variable [HasDerivedCategory.{q'} AddCommGrpCat]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat)]

end AbelianGroups

section Modules

variable {C : Type u} [Category.{v} C]
variable {B : Type w} [Ring B]
variable [HasColimitsOfShape Cᵒᵖ (ModuleCat B)]
variable [HasDerivedCategory.{q'} (ModuleCat B)]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ ModuleCat B)]

end Modules

end CategoryTheory.DerivedColimit
