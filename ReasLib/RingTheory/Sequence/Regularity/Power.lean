/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Positive powers of regular sequences

@stack 07DV

Regularity is invariant under replacing each entry of a finite sequence by a positive power.
-/

universe u v

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end RingTheory.Sequence
