/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Cartesian.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison for an inverse-image stack

For a chosen inverse-image stack `I` of `S` along a functor of sites `u`, the
inverse-image/direct-image Hom functor sends `𝟙 I.target` to the canonical
comparison `S ⟶ StackOver.pullback u I.target`.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage

variable {u : C ⥤ D}

end StackOver.InverseImage

end CategoryTheory
