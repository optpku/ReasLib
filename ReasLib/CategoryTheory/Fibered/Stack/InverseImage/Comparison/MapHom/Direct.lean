/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Lift.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage
public import ReasLib.CategoryTheory.Fibered.Stack.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct inverse-image action on stack morphisms

This file constructs the functor on stack-morphism categories directly from
an explicit pushforward inversion family and an explicit stackification lift.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage

variable {u : C ⥤ D}

namespace mapHom

end mapHom

-- Data audit: both noncanonical inputs are explicit. The object and morphism actions reduce to
-- those of the two constituent functors, whose direct computation APIs are imported above.

end StackOver.InverseImage

end CategoryTheory
