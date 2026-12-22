/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.GabrielPopescu
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived Gabriel-Popescu embedding

The exact Gabriel-Popescu left adjoint induces a functor on derived categories. Its
right adjoint is the K-injective total right derived functor of the canonical module
embedding. This file owns the resulting adjunction and its full-faithfulness API.
-/

open CategoryTheory Limits ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian.GabrielPopescu.Derived

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]

/-- The module category associated to the distinguished separator of `C`. -/
@[stacks 0F5V "module category"]
abbrev Modules := ModuleCat (End (separator C))ᵐᵒᵖ

variable [HasDerivedCategory.{w} C]

/-- The exact Gabriel-Popescu functor on derived categories. -/
@[stacks 0F5V "left derived functor"]
noncomputable abbrev left : DerivedCategory (Modules C) ⥤ DerivedCategory C :=
  (tensorObj (separator C)).mapDerivedCategory

/-- The Gabriel-Popescu left adjoint applied degreewise to cochain complexes. -/
@[stacks 0F5V "left adjoint on complexes"]
abbrev complexLeft : CochainComplex (Modules C) ℤ ⥤ CochainComplex C ℤ :=
  (tensorObj (separator C)).mapHomologicalComplex (up ℤ)

/-- The Gabriel-Popescu embedding applied degreewise to cochain complexes. -/
@[stacks 0F5V "right adjoint on complexes"]
abbrev complexRight : CochainComplex C ℤ ⥤ CochainComplex (Modules C) ℤ :=
  (preadditiveCoyonedaObj (separator C)).mapHomologicalComplex (up ℤ)

/-- The comparison exhibiting `left C` as the cochain-level left derived functor. -/
@[stacks 0F5V "left derived comparison"]
noncomputable abbrev leftComparison :
    (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C)) ⋙
        left C ⟶
      complexLeft C ⋙ (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  (tensorObj (separator C)).mapDerivedCategoryFactors.hom

end CategoryTheory.IsGrothendieckAbelian.GabrielPopescu.Derived
