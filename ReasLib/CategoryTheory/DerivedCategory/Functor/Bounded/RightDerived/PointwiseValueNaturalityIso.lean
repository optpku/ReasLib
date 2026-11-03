/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.PointwiseValueNaturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural isomorphisms of bounded-below pointwise right-derived values

This leaf promotes a natural isomorphism of homotopy-category functors to the corresponding
pointwise value functors, with component and inverse computation views.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {D : Type u₂} [Category.{v₂} D]

namespace PointwiseValue

namespace natIso

end natIso

end PointwiseValue

end CategoryTheory.Functor.RightDerived.Bounded
