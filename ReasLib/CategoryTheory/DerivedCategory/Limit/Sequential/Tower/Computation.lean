/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Diagram.Computation
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Stage.Transition
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Tower

@[expose] public section

/-!
# Computation Rules for the Derived Stage Tower

This leaf exposes object, transition, and morphism formulas without requiring
downstream users to unfold `Functor.ofOpSequence` or `NatTrans.ofOpSequence`.
-/

open CategoryTheory
open Opposite

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Stage

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

namespace tower

end tower

namespace TowerFunctor

end TowerFunctor

end CategoryTheory.DerivedLimit.Stage
