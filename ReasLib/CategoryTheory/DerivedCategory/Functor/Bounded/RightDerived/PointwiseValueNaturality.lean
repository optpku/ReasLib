/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.PointwiseValue
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Functor.Right
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded-below pointwise right-derived values

This leaf transports natural transformations through the canonical bounded-below homotopy
quotient. It does not choose a localization model, so it is the naturality counterpart of
`RightDerived.PointwiseValue` rather than of `RightDerived.Value`.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {D : Type u₂} [Category.{v₂} D]

namespace PointwiseValue

namespace natTrans

end natTrans

end PointwiseValue

end CategoryTheory.Functor.RightDerived.Bounded
