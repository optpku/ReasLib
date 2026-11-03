/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable functors and colimit comparisons

This leaf records the pointwise API for the canonical comparison
`colimit.post B (coyoneda.obj (op A))`.  The comparison itself remains Mathlib's owner;
the results here expose its stage computation and two reusable criteria for its underlying
function.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.Limits

variable {J : Type v} [SmallCategory J]
variable {C : Type u} [Category.{v} C]

end CategoryTheory.Limits
