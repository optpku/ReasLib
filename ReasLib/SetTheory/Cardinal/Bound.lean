/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

noncomputable section

universe u

open scoped Cardinal

namespace Cardinal

/-- The maximum of the countable power of a cardinal and its successor cardinal. -/
noncomputable def countableSuccBound (kappa : Cardinal.{u}) : Cardinal.{u} :=
  max (kappa ^ ℵ₀) (Order.succ kappa)

end Cardinal
