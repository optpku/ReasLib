/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.IsConnected
public import ReasLib.CategoryTheory.Functor.Additive.Constant
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.Functor.Derived.Model
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant-colimit counits over a point

The counit of the constant-diagram/colimit adjunction is invertible for a connected indexing
category. Its derived analogue is invertible when the indexing category has an initial or
terminal object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe q q' u v w

namespace CategoryTheory.DerivedColimit

section Underived

variable {C : Type u} [Category.{v} C]
variable {A : Type w} [Category A]
variable [HasColimitsOfShape Cᵒᵖ A]

end Underived

section Derived

variable {C : Type u} [Category.{v} C]
variable {A : Type w} [Category A] [Abelian A]
variable [HasDerivedCategory.{q'} A]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ A)]
variable [HasColimitsOfShape Cᵒᵖ A]

/-- The derived inverse image for the projection from `C` to a point. -/
@[stacks 08Q7 "derived constant inverse image"]
noncomputable abbrev derivedConstant :
    DerivedCategory.{q'} A ⥤ DerivedCategory.{q} (Cᵒᵖ ⥤ A) :=
  (Functor.const (Cᵒᵖ) : A ⥤ Cᵒᵖ ⥤ A).mapDerivedCategory

end Derived

section SourceSpecializations

variable {C : Type u} [Category.{v} C]

section AbelianGroups

variable [HasDerivedCategory.{q'} AddCommGrpCat]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat)]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat]

end AbelianGroups

section Modules

variable {B : Type w} [Ring B]
variable [HasDerivedCategory.{q'} (ModuleCat B)]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ ModuleCat B)]
variable [HasColimitsOfShape Cᵒᵖ (ModuleCat B)]

end Modules

end SourceSpecializations

end CategoryTheory.DerivedColimit
