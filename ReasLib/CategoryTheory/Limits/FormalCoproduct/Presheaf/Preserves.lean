/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Preservation by formal-coproduct presheaves

The formal-coproduct presheaf construction preserves the colimits and limits
that make semi-representable families useful as a reusable presentation layer.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

end FormalCoproduct
end Limits

end CategoryTheory
