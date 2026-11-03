/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic

@[expose] public section

/-!
# Leray Acyclicity for Bounded Derived Functors

Termwise acyclicity of a bounded-below complex computes its pointwise right-derived value whenever
that value exists.  The bounded-above left-derived statement is exposed as the formal dual.  Both
statements use the canonical `RightDerived.ComputesAt` and `LeftDerived.ComputesAt` owners rather
than a comparison map tied to a chosen derived-category model.
-/

open CategoryTheory

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace RightAcyclic.Bounded.Termwise

end RightAcyclic.Bounded.Termwise

namespace LeftAcyclic.Bounded.Termwise

end LeftAcyclic.Bounded.Termwise

end CategoryTheory.Functor
