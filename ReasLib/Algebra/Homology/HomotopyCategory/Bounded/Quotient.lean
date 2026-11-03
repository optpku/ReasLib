/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

@[expose] public section

/-!
# Quotients into Bounded Homotopy Categories

This leaf compares the homotopy quotient with the bounded-below, bounded-above, and bounded
full subcategories. The project-owned bounded-above and bounded quotient functors are restrictions
of the ambient homotopy quotient; their object, morphism, and inclusion computations are exposed
uniformly with Mathlib's bounded-below quotient.
-/

open CategoryTheory
open ComplexShape

universe v u

namespace CategoryTheory

variable (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜]

namespace HomotopyCategory.Minus

end HomotopyCategory.Minus

namespace HomotopyCategory.Bounded

end HomotopyCategory.Bounded

end CategoryTheory

namespace HomotopyCategory.Plus

variable (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜]

end HomotopyCategory.Plus

