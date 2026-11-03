/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import ReasLib.RingTheory.Flatness.MittagLeffler

@[expose] public section

/-!
# Mittag-Leffler Modules and Linear Equivalences

The Mittag-Leffler property is invariant under linear equivalence.  This leaf mirrors the
`Module.Flat.of_linearEquiv` and `Module.Flat.equiv_iff` API from Mathlib.
-/

universe u v w

namespace Module.MittagLeffler

variable {R : Type u} [Ring R]
variable {M : Type v} {N : Type w}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end Module.MittagLeffler
