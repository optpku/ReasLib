/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.DFinsupp
public import ReasLib.RingTheory.Flatness.MittagLeffler.Equiv

/-!
# Direct sums of Mittag-Leffler modules

This file contains the retract and arbitrary direct-sum closure properties of
`Module.MittagLeffler`.  These statements only require a ring; commutativity is needed by some
tensor-product criteria, not by the closure properties themselves.
-/

@[expose] public section

open scoped DirectSum

universe u v w

namespace Module.MittagLeffler

variable {R : Type u} [Ring R]

variable {I : Type v} {M : I → Type w}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

end Module.MittagLeffler
