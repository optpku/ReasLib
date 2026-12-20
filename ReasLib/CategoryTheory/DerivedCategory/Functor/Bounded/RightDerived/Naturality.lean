/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of canonical bounded-below right-derived functors

Natural transformations of additive functors induce natural transformations between their
canonical total right-derived functors on bounded-below derived categories.  This is the
bounded-below specialization of Mathlib's universal `Functor.rightDerivedNatTrans` construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]

/-- A natural transformation of additive functors induces a natural transformation between
their canonical bounded-below total right-derived functors. -/
@[stacks 05T2 "naturality of bounded-below total right-derived functors"]
noncomputable def map
    {F G : A ⥤ B} [F.Additive] [G.Additive]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    [G.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (τ : F ⟶ G) : functor F ⟶ functor G :=
  RightDerived.mapNatTrans
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A) (NatTrans.toBoundedBelowDerived τ)

end CategoryTheory.Functor.RightDerived.Bounded
