/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.Data.List.TFAE

/-!
# Criteria for finite limits and colimits

Finite limits and colimits can be recognized from their standard generating shapes. Named
pairwise equivalences complement the symmetric TFAE statements so callers do not depend on list
indices.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C]

namespace HasFiniteLimits

end HasFiniteLimits

namespace HasFiniteColimits

end HasFiniteColimits

end CategoryTheory.Limits
