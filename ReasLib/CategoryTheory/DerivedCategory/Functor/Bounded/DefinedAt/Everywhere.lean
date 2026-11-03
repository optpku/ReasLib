/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Globally natural bounded value comparisons

When the ambient derived functor is source-defined everywhere, its bounded and unbounded
pointwise-value functors are canonically naturally isomorphic after applying the bounded derived
inclusion.  The required bounded source-definedness is inferred automatically.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace RightDerived.Value

namespace boundedBelowNatIso

end boundedBelowNatIso

namespace boundedBelowNatIso

end boundedBelowNatIso

end RightDerived.Value

namespace LeftDerived.Value

namespace boundedAboveNatIso

end boundedAboveNatIso

namespace boundedAboveNatIso

end boundedAboveNatIso

end LeftDerived.Value

end CategoryTheory.Functor
