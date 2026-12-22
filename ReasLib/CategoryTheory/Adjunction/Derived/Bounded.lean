/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.CategoryTheory.Abelian.Injective.Enough
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-below derived adjunctions with an exact left adjoint

An exact left adjoint acts directly on bounded-below derived categories, while its additive right
adjoint is represented by the canonical total right-derived functor.  This file packages the
localization maps and the absolute-derived pair needed to retain the adjunction.  The pair is
supplied canonically when the source of the right adjoint has enough injectives. On injective
complexes the right-derived unit is invertible, and this remains so after the exact left action.
Thus site, ringed-space, and module-theoretic developments can specialize one common construction.
-/

open CategoryTheory

noncomputable section

universe w vC vD uC uD

namespace CategoryTheory.Adjunction.Derived.Plus

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [Abelian C] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]

/-- The canonical bounded-below right-derived action of an additive right adjoint. -/
@[stacks 015A "right adjoint on bounded-below derived categories"]
noncomputable abbrev right (R : D ⥤ C) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso D)] :
    DerivedCategory.Plus D ⥤ DerivedCategory.Plus C :=
  Functor.RightDerived.Bounded.functor R

/-- The localization unit of the canonical bounded-below right-derived action. -/
@[stacks 015A "bounded-below right-derived unit"]
noncomputable abbrev rightUnit (R : D ⥤ C) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso D)] :
    R.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ right R :=
  Functor.RightDerived.Bounded.unit R

end CategoryTheory.Adjunction.Derived.Plus
