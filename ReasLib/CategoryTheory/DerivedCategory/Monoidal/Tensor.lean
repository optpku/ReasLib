/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Homology.HomotopyCategory.Lift
public import ReasLib.Algebra.Homology.HomotopyCategory.TotalFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-factor derived tensor functors

This leaf separates the concrete homotopy-level tensor construction from the
additional existence theorem needed to left derive it.  The construction works
in every monoidal abelian category in which cochain tensor totalization is
available; a `DerivedTensor.Has` instance records only the non-formal
derivability input.
@stack 064M
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe v u w

namespace CategoryTheory.DerivedCategory

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ (K L : CochainComplex C ℤ),
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]

/-- Totalized tensoring with a fixed right cochain complex. -/
noncomputable abbrev DerivedTensor.Right.complexFunctor
    (P : CochainComplex C ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  ((curriedTensor C).map₂CochainComplex).flip.obj P

/-- Totalized tensoring with a fixed left cochain complex. -/
noncomputable abbrev DerivedTensor.Left.complexFunctor
    (P : CochainComplex C ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  ((curriedTensor C).map₂CochainComplex).obj P

namespace DerivedTensor

end DerivedTensor

end

end CategoryTheory.DerivedCategory
