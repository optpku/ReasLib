/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients by regular elements

This leaf gives a canonical, specification-facing quotient for a divisibility
statement by a left-regular element.  The choice is internal to the owner;
downstream users reason through the multiplication and uniqueness API.
-/

@[expose] public section

noncomputable section

universe u

namespace IsLeftRegular

variable {R : Type u} [Monoid R]

/-- The unique right factor of `b` after division by a left-regular divisor `a`. -/
@[stacks 052Q "quotient by a left-regular divisor"]
noncomputable def quotient {a b : R} (ha : IsLeftRegular a)
    (hab : ∃ c, a * c = b) : R :=
  hab.choose

end IsLeftRegular
