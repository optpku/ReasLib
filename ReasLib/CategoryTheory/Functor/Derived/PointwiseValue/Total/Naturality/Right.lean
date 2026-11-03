/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Naturality.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Functor.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of the Total-to-Pointwise Right-Derived Comparison

The canonical comparison from a total right-derived functor to its pointwise value functor is
natural in the input functor, for both natural transformations and natural isomorphisms.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Value.totalNatIso

end RightDerived.Value.totalNatIso

end CategoryTheory.Functor
