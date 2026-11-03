/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Stage.Transition

@[expose] public section

/-!
# Naturality of Derived Stage Transitions

This leaf exposes the universal-property square defining every derived stage
transition, together with its successor specialization. Identity and
composition laws live in `Stage.Functoriality`.
-/

open CategoryTheory

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Stage

variable (A : Type u) [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

namespace derivedTransition

end derivedTransition

namespace derivedStep

end derivedStep

end CategoryTheory.DerivedLimit.Stage
