/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import ReasLib.Algebra.Ring.CommutatorQuotient

/-!
# Additive identification of a commutative ring with its commutator quotient
-/

@[expose] public section

noncomputable section

universe u

open Ring
open scoped Ring

namespace Ring.CommutatorQuotient

variable {R : Type u} [CommRing R]

end Ring.CommutatorQuotient
