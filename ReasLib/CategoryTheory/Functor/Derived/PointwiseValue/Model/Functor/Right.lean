/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Right-Derived Models as Functors of Pointwise Values

The objectwise comparison from an arbitrary right-derived model is assembled into a natural
isomorphism after precomposition with the localization functor.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Value.modelNatIso

end RightDerived.Value.modelNatIso

end CategoryTheory.Functor
