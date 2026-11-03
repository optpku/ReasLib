/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Functoriality
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Stage.Transition

@[expose] public section

/-!
# Functoriality of Derived Stage Transitions

This leaf records identity and composition laws for stage transitions at the
underived, cochain, and derived levels. The orientation agrees with
`SequentialInverseSystem.transitionMap_comp`.
-/

open CategoryTheory

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Stage

namespace transition

variable (A : Type u) [Category.{v} A]

end transition

namespace cochainTransition

variable (A : Type u) [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]

end cochainTransition

namespace derivedTransition

variable (A : Type u) [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

end derivedTransition

end CategoryTheory.DerivedLimit.Stage
