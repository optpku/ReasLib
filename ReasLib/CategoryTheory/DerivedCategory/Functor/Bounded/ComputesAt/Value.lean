/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.ComputesAt.Instances
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded and Unbounded Values at Computing Objects

For a bounded homotopy object which computes an unbounded pointwise derived value, the bounded
computation is inferred automatically.  The two concrete pointwise values are then compared by
the computation isomorphisms and the canonical inclusion comparison.
-/

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]

namespace RightDerived.ComputesAt.boundedBelowValueIso

end RightDerived.ComputesAt.boundedBelowValueIso

namespace LeftDerived.ComputesAt.boundedAboveValueIso

end LeftDerived.ComputesAt.boundedAboveValueIso

end CategoryTheory.Functor
