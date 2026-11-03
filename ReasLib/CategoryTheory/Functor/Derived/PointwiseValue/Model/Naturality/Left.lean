/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Functor.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Functor.Left
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Left-Derived Model Comparisons

A morphism between arbitrary left-derived models that commutes with their counits induces the
same map on pointwise values as the underlying natural transformation.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace LeftDerived.Value.modelNatIso

end LeftDerived.Value.modelNatIso

end CategoryTheory.Functor
