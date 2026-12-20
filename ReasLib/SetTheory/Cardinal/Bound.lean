/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.Cardinal.Basic

/-!
# A bound for countable powers and successor cardinals

For a cardinal `κ`, `Cardinal.countableSuccBound κ` is the larger of
`κ ^ ℵ₀` and the successor cardinal of `κ`. It therefore bounds the
cardinality of countable sequences from a type of size `κ` and is strictly
larger than `κ`.
-/

@[expose] public section

noncomputable section

universe u

open scoped Cardinal

namespace Cardinal

/-- The maximum of the countable power of a cardinal and its successor cardinal. -/
noncomputable def countableSuccBound (kappa : Cardinal.{u}) : Cardinal.{u} :=
  max (kappa ^ ℵ₀) (Order.succ kappa)

end Cardinal
