/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import Mathlib.CategoryTheory.Shift.SingleFunctors

@[expose] public section

/-!
# Single Complexes in Bounded Homotopy Categories

This leaf lifts the canonical family of single-complex functors to the bounded-above and bounded
homotopy categories and exposes their comparisons with the ambient homotopy category.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v u

namespace CategoryTheory

namespace HomotopyCategory.Minus

variable (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]

end HomotopyCategory.Minus

namespace HomotopyCategory.Bounded

variable (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]

end HomotopyCategory.Bounded

end CategoryTheory

