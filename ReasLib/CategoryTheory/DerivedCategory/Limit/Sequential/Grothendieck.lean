/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Invariant

@[expose] public section

/-!
# Sequential Derived Limits in Grothendieck Abelian Categories

This leaf constructs the standard stagewise pro-invariant derived-limit model
under Grothendieck and exact-countable-product hypotheses.
@stack 07KX
@stack 0CQD
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

namespace Pro.Invariant

end Pro.Invariant

end CategoryTheory.DerivedLimit
