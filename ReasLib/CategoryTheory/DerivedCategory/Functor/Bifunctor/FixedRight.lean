/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.TotalFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! # Fixed-right derived additive bifunctors -/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v u w

namespace CategoryTheory.DerivedCategory.Bifunctor.Right

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C]
variable (T : C ⥤ C ⥤ C) [T.Additive] [∀ X : C, (T.obj X).Additive]
variable [∀ (K L : CochainComplex C ℤ),
  HomologicalComplex.HasMapBifunctor K L T (up ℤ)]

variable (E : DerivedCategory C)

end CategoryTheory.DerivedCategory.Bifunctor.Right

end
