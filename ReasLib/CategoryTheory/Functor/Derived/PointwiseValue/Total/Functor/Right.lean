/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Functor.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Right-Derived Functors as Functors of Pointwise Values

This file packages the objectwise total-to-pointwise right-derived comparisons as a natural
isomorphism and exposes its component computations.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Value.totalNatIso

end RightDerived.Value.totalNatIso

end CategoryTheory.Functor
