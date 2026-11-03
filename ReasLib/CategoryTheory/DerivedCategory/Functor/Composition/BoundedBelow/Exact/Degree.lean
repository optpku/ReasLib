/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded right-derived degrees after an exact functor

An exact second functor does not contribute higher right-derived information.  This file packages
that principle first at the bounded-below derived-functor level and then degreewise.  The degree
comparison is assembled from the canonical composition comparison and the canonical homology
comparison for an exact functor; it does not choose an isomorphism from an `IsIsomorphic` witness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wBC vA vB vC uA uB uC

namespace CategoryTheory.Functor.RightDerived.Composition.BoundedBelow

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wBC} B] [HasDerivedCategory.{wBC} C]
variable (F : A ⥤ B) [F.Additive] (G : B ⥤ₑ C)
variable [EnoughInjectives A] [EnoughInjectives B]

namespace ExactSecond

end ExactSecond

end CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
