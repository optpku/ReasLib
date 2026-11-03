/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Value
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded value comparisons on denominators

The bounded/unbounded comparison of pointwise derived values is computed directly on the
canonical morphism attached to a quasi-isomorphism.  These formulas hide the corresponding
localization comma object and the ambient image of its denominator.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace RightDerived.Value.boundedBelowIso

end RightDerived.Value.boundedBelowIso

namespace LeftDerived.Value.boundedAboveIso

end LeftDerived.Value.boundedAboveIso

end CategoryTheory.Functor
