/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition

@[expose] public section

/-!
# Functoriality of Bounded Homotopy Categories

@stack 014X

This leaf restricts an additive functor to the bounded-below, bounded-above, and bounded
homotopy categories. It owns the inclusion and composition comparisons and the induced
additive, shift-compatible, and triangulated instances.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v u

namespace CategoryTheory.Functor.Homotopy

variable {𝒜 : Type u} {ℬ : Type*}
  [Category.{v} 𝒜] [Category ℬ]
  [Preadditive 𝒜] [Preadditive ℬ]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Minus

end Minus

namespace Bounded

end Bounded

namespace Bounded

end Bounded

end CategoryTheory.Functor.Homotopy

