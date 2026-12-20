/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedAbove
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedBelow
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Comparison
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Canonical Bounded-Below Right Derived Functor

This file specializes the total right-derived construction to bounded-below homotopy and derived
categories.  It also owns the resolution-independent degreewise vanishing condition used by
finite-cohomological-dimension arguments.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
  (F : A ⥤ B) [F.Additive]

/-- The canonical bounded-below right derived functor of `F`. -/
@[stacks 015A]
abbrev functor
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  F.toBoundedBelowDerived.totalRightDerived
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A)

/-- The canonical localization unit of the bounded-below right derived
functor. -/
@[stacks 015A]
noncomputable abbrev unit
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    F.toBoundedBelowDerived ⟶
      (DerivedCategory.Plus.Qh :
        HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A) ⋙ functor F :=
  F.toBoundedBelowDerived.totalRightDerivedUnit
    (DerivedCategory.Plus.Qh :
      HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A)

/-- The degree-`i` functor of the canonical bounded-below right derived functor. -/
@[stacks 015A]
abbrev degree
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (i : ℤ) : A ⥤ B :=
  RightDerived.degree (functor F) i

namespace Vanishes

/-- The canonical bounded-below right derived functor vanishes in degree `n`. -/
@[stacks 07K7]
abbrev inDegree
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (n : ℕ) : Prop :=
  IsZero (degree F n)

end Vanishes

end CategoryTheory.Functor.RightDerived.Bounded
