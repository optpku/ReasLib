/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Bounded.DeltaFunctor
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor
import StacksCheckRecall

@[expose] public section

/- Lemma 13.20.3 is the canonical delta-functor structure on the bounded-below
derived localization of cochain complexes, and its degree-zero specialization.
For any exact `RF : D⁺(A) ⥤ D⁺(B)`, postcomposition gives the two source
delta functors. -/

open CategoryTheory
open CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
  [RF.CommShift ℤ] [RF.IsTriangulated]

@[stacks 0159] #check @DerivedCategory.Plus.Qh.compInclusionIso

end CategoryTheory
