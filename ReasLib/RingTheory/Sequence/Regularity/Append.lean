/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Appending regular sequences

Regularity of concatenated sequences can be characterized by regularity of a
prefix and of the remaining sequence on the quotient by that prefix.
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end RingTheory.Sequence.IsRegular
