/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Idempotent

/-!
# Polynomial Corrections of Nearly Idempotent Elements

This leaf owns the ring-level correction of an element whose idempotency defect is
nilpotent.  It is independent of the commutative ideal predicates in the parent
module, so noncommutative downstream users can import this leaf directly.
-/

@[expose] public section

universe u

open scoped Polynomial

namespace IsNilpotent

variable {A : Type u} [Ring A]

end IsNilpotent
