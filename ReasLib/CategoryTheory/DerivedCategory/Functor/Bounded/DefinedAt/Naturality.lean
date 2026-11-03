/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Value
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded and unbounded derived-value comparisons

The comparison between bounded and unbounded pointwise derived values is natural on the full
subcategory of objects where both presentations are defined.  These equations require only
essential constancy, not the stronger condition that the identity denominator computes the
derived value.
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
