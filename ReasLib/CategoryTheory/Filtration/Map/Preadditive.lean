/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Map
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-!
# Additive Functoriality of Filtered Objects

This leaf supplies additive instances for the functors constructed in
`Filtration.Map`.  The mono-preserving filtration construction itself remains available without
preadditive assumptions.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace DecreasingFilteredObject

section Additive

end Additive

end DecreasingFilteredObject
end CategoryTheory
